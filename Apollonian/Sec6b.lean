module

public import Apollonian.Sec6a
public import Apollonian.Sec3c
import Apollonian.Sec6_Imports
import Apollonian.Sec5a
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.NumberTheory.ZetaValues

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
  have hCpos : 0 < P.C := P.C_pos
  have h1C : (1 + P.C) ≠ 0 := by linarith
  have hgap_pos : 0 < Sec3.delta - P.Θ₁ := sub_pos.mpr P.Θ₁_lt_delta
  let ε : ℝ := P.C / (10 * (1 + P.C)) - (Sec3.delta - P.Θ₁) / 10
  have hε : 0 < ε := by
    have hdiv : P.C / (10 * (1 + P.C)) = (P.C / (1 + P.C)) / 10 := by
      field_simp [h1C]
    dsimp only [ε]
    linarith
  let N₀ : ℕ := max 2 (Nat.ceil ((2 : ℝ) ^ (100 / ε)))
  refine ⟨N₀, le_trans (by decide : 1 ≤ 2) (le_max_left _ _), fun N hN => ?_⟩
  have hN_gt1 : (1 : ℝ) < (N : ℝ) := by
    have h2 : 2 ≤ N := le_trans (le_max_left _ _) hN
    exact_mod_cast (by omega : 1 < N)
  have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := by linarith
  have hT_gt1 : 1 < Sec3.paramT (N : ℝ) := Real.one_lt_rpow hN_gt1 (by norm_num)
  have hT_nonneg : 0 ≤ Sec3.paramT (N : ℝ) := by linarith
  have hK₀_eq : P.K₀ (N : ℝ) = Sec3.paramT (N : ℝ) ^ ((Sec3.delta - P.Θ₁) / 10) := by
    simp only [Sec3.CircleParams.K₀, Sec3.CircleParams.Q₀]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT_nonneg]
    congr 1; norm_num; ring
  have hT₂_eq : P.T₂ (N : ℝ) ^ (1 / 10 : ℝ) =
      Sec3.paramT (N : ℝ) ^ (P.C / (10 * (1 + P.C))) := by
    simp only [Sec3.CircleParams.T₂, Sec3.CircleParams.T₁]
    rw [← Real.rpow_mul hT_nonneg, ← Real.rpow_mul hT_nonneg]
    congr 1
    field_simp [h1C]
  refine ⟨?_, ?_⟩
  · rw [hK₀_eq]
    exact Real.one_lt_rpow hT_gt1 (by positivity)
  · rw [hK₀_eq, hT₂_eq]
    have hN_ge : (2 : ℝ) ^ (100 / ε) ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_trans (le_max_right _ _) hN))
    have h2_le : (2 : ℝ) ≤ Sec3.paramT (N : ℝ) ^ ε := by
      have hpow : (2 : ℝ) ≤ (N : ℝ) ^ (ε / 100) := by
        calc (2 : ℝ) = ((2 : ℝ) ^ (100 / ε)) ^ (ε / 100) := by
              rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
              have h1 : (100 / ε) * (ε / 100) = 1 := by field_simp [hε.ne']
              rw [h1, Real.rpow_one]
          _ ≤ (N : ℝ) ^ (ε / 100) :=
              Real.rpow_le_rpow (by positivity) hN_ge (by positivity)
      calc (2 : ℝ) ≤ (N : ℝ) ^ (ε / 100) := hpow
        _ = Sec3.paramT (N : ℝ) ^ ε := by
            rw [Sec3.paramT, ← Real.rpow_mul hN_nonneg]
            congr 1; ring
    calc 2 * Sec3.paramT (N : ℝ) ^ ((Sec3.delta - P.Θ₁) / 10)
        ≤ Sec3.paramT (N : ℝ) ^ ε * Sec3.paramT (N : ℝ) ^ ((Sec3.delta - P.Θ₁) / 10) :=
          mul_le_mul_of_nonneg_right h2_le (Real.rpow_nonneg hT_nonneg _)
      _ = Sec3.paramT (N : ℝ) ^ (ε + (Sec3.delta - P.Θ₁) / 10) :=
          (Real.rpow_add (by linarith) _ _).symm
      _ = Sec3.paramT (N : ℝ) ^ (P.C / (10 * (1 + P.C))) := by
          congr 1; dsimp only [ε]; ring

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
  have hsum_abs : Summable (fun q : ℕ => |localTerm v (eVec 3) n q|) := by
    simpa only [wVec_zero_one] using (summable_abs_localTerm v hF hprim 0 1 hn).1
  have hsum : Summable (fun q : ℕ => localTerm v (eVec 3) n q) := hsum_abs.of_abs
  have hceil : 1 ≤ ⌈Q₀⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hQ₀).ne'
  have hrange : Finset.range ⌈Q₀⌉₊ = insert 0 (Finset.Ico 1 ⌈Q₀⌉₊) := by
    ext q
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  have hpart : partialSingularSeries v (eVec 3) Q₀ n =
      ∑ q ∈ Finset.range ⌈Q₀⌉₊, localTerm v (eVec 3) n q := by
    unfold partialSingularSeries
    rw [hrange, Finset.sum_insert (by simp), localTerm_zero, zero_add]
  have hdiff : singularSeries v n - partialSingularSeries v (eVec 3) Q₀ n =
      ∑' k : ℕ, localTerm v (eVec 3) n (k + ⌈Q₀⌉₊) := by
    rw [singularSeries_eq_tsum v hF hprim hn, hpart, ← hsum.sum_add_tsum_nat_add ⌈Q₀⌉₊,
      add_sub_cancel_left]
  rw [hdiff]
  have hsum_tail_abs : Summable (fun k : ℕ => ‖localTerm v (eVec 3) n (k + ⌈Q₀⌉₊)‖) := by
    simpa only [Real.norm_eq_abs] using (summable_nat_add_iff ⌈Q₀⌉₊).mpr hsum_abs
  have hle : |∑' k : ℕ, localTerm v (eVec 3) n (k + ⌈Q₀⌉₊)| ≤
      ∑' k : ℕ, |localTerm v (eVec 3) n (k + ⌈Q₀⌉₊)| := by
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_tail_abs
  exact le_trans hle (by simpa only [wVec_zero_one] using tail_localTerm_le v hF hprim 0 1 hn hQ₀)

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
  have hXpos : 0 < Sec3.paramX N := Real.rpow_pos_of_pos hN _
  have hhat_neg : ∀ x : ℝ, Sec3.hatFn (-x) = Sec3.hatFn x := fun x => by
    unfold Sec3.hatFn
    rw [sub_neg_eq_add, ← sub_eq_add_neg, min_comm]
  have hmaj_symm : ∀ θ : ℝ, Sec3.majorWeight P N (1 - θ) = Sec3.majorWeight P N θ := by
    intro θ
    unfold Sec3.majorWeight
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq1 : 1 ≤ q := (Finset.mem_Ico.mp hq).1
    by_cases hq_eq1 : q = 1
    · subst hq_eq1
      have hfilt : ({r ∈ Finset.range 1 | Nat.Coprime r 1} : Finset ℕ) = {0} := by decide
      simp only [hfilt, Finset.sum_singleton]
      let e : ℤ ≃ ℤ := ⟨fun m => -m - 1, fun m => -m - 1, fun m => by dsimp; omega,
        fun m => by dsimp; omega⟩
      rw [← finsum_comp_equiv e]
      refine finsum_congr fun m => ?_
      have harg : N / P.K₀ N * (1 - θ + ((e m : ℤ) : ℝ) - (0 : ℕ) / (1 : ℕ)) =
          -(N / P.K₀ N * (θ + (m : ℝ) - (0 : ℕ) / (1 : ℕ))) := by
        simp only [e, Equiv.coe_fn_mk]; push_cast; ring
      rw [harg, hhat_neg]
    · have hq2 : 2 ≤ q := by omega
      have hqne : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
      have hmap : ∀ r ∈ Finset.filter (fun r => Nat.Coprime r q) (Finset.range q),
          q - r ∈ Finset.filter (fun r => Nat.Coprime r q) (Finset.range q) := by
        intro r hr
        rw [Finset.mem_filter, Finset.mem_range] at hr ⊢
        obtain ⟨hr_lt, hr_cop⟩ := hr
        have hr_ne0 : r ≠ 0 := by
          intro h0; subst h0
          have h1 := hr_cop.gcd_eq_one
          rw [Nat.gcd_zero_left] at h1
          omega
        refine ⟨by omega, ?_⟩
        rw [Nat.coprime_iff_gcd_eq_one]
        apply Nat.eq_one_of_dvd_one
        rw [← hr_cop.gcd_eq_one]
        refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right (q - r) q)
        have h1 := Nat.gcd_dvd_left (q - r) q
        have h2 := Nat.gcd_dvd_right (q - r) q
        have hadd : q - r + r = q := Nat.sub_add_cancel (le_of_lt hr_lt)
        have h2' : (q - r).gcd q ∣ q - r + r := by rwa [hadd]
        exact (Nat.dvd_add_right h1).mp h2'
      refine Finset.sum_nbij' (fun r => q - r) (fun r => q - r) hmap hmap ?_ ?_ ?_
      · intro r hr
        rw [Finset.mem_filter, Finset.mem_range] at hr; omega
      · intro r hr
        rw [Finset.mem_filter, Finset.mem_range] at hr; omega
      · intro r hr
        rw [Finset.mem_filter, Finset.mem_range] at hr
        rw [← finsum_comp_equiv (Equiv.neg ℤ)]
        refine finsum_congr fun m => ?_
        have hsub : ((q - r : ℕ) : ℝ) / (q : ℝ) = 1 - (r : ℝ) / (q : ℝ) := by
          rw [Nat.cast_sub (le_of_lt hr.1)]
          field_simp [hqne]
        have harg : N / P.K₀ N * (1 - θ + ((Equiv.neg ℤ m : ℤ) : ℝ) - (r : ℝ) / (q : ℝ)) =
            -(N / P.K₀ N * (θ + (m : ℝ) - ((q - r : ℕ) : ℝ) / (q : ℝ))) := by
          rw [hsub]
          simp only [Equiv.neg_apply, Int.cast_neg]
          ring
        rw [harg, hhat_neg]
  have heChar_int : ∀ k : ℤ, eChar (k : ℝ) = 1 := fun k => by
    unfold eChar
    rw [show 2 * (Real.pi : ℂ) * Complex.I * ((k : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) by
      push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I k
  have heChar_add : ∀ x y : ℝ, eChar (x + y) = eChar x * eChar y := fun x y => by
    unfold eChar
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  have hconj_eChar : ∀ x : ℝ, starRingEnd ℂ (eChar x) = eChar (-x) := fun x => by
    unfold eChar
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
    ring
  have heChar_one_sub : ∀ (k : ℤ) (θ : ℝ),
      eChar ((1 - θ) * (k : ℝ)) = starRingEnd ℂ (eChar (θ * (k : ℝ))) := fun k θ => by
    rw [show (1 - θ) * (k : ℝ) = (k : ℝ) + (-(θ * (k : ℝ))) by ring,
      heChar_add, heChar_int, one_mul, hconj_eChar]
  have hRN_symm : ∀ θ : ℝ, Sec3.RN_hat v Υ P N (1 - θ) = starRingEnd ℂ (Sec3.RN_hat v Υ P N θ) := by
    set B : ℤ := ⌈2 * Sec3.paramX N⌉
    let S : Finset (ℤ × ℤ) := Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B
    have hB : 2 * Sec3.paramX N ≤ (B : ℝ) := Int.le_ceil _
    have hsupp : ∀ (p : Gamma × Gamma) (θ : ℝ),
        (Function.support fun xy : ℤ × ℤ =>
          if Int.gcd (2 * xy.1) xy.2 = 1 then
            ((Υ (2 * (xy.1 : ℝ) / Sec3.paramX N) * Υ ((xy.2 : ℝ) / Sec3.paramX N) : ℝ) : ℂ) *
              eChar (θ * ((Sec5b.tag v p).eval (2 * xy.1) xy.2 : ℝ))
          else 0) ⊆ (S : Set (ℤ × ℤ)) := by
      intro p θ xy hxy
      rw [Function.mem_support] at hxy
      have hwne : Υ (2 * (xy.1 : ℝ) / Sec3.paramX N) * Υ ((xy.2 : ℝ) / Sec3.paramX N) ≠ 0 := by
        intro h0; apply hxy; simp [h0]
      have hxmem := Υ.tsupport_subset (subset_tsupport _ (Function.mem_support.mpr (left_ne_zero_of_mul hwne)))
      have hymem := Υ.tsupport_subset (subset_tsupport _ (Function.mem_support.mpr (right_ne_zero_of_mul hwne)))
      have hx1 : 1 * Sec3.paramX N ≤ 2 * (xy.1 : ℝ) := (le_div_iff₀ hXpos).mp hxmem.1
      have hx2 : 2 * (xy.1 : ℝ) ≤ 2 * Sec3.paramX N := (div_le_iff₀ hXpos).mp hxmem.2
      have hy1 : 1 * Sec3.paramX N ≤ (xy.2 : ℝ) := (le_div_iff₀ hXpos).mp hymem.1
      have hy2 : (xy.2 : ℝ) ≤ 2 * Sec3.paramX N := (div_le_iff₀ hXpos).mp hymem.2
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · exact_mod_cast (by linarith : (-(B : ℝ)) ≤ (xy.1 : ℝ))
      · exact_mod_cast (by linarith : (xy.1 : ℝ) ≤ (B : ℝ))
      · exact_mod_cast (by linarith : (-(B : ℝ)) ≤ (xy.2 : ℝ))
      · exact_mod_cast (by linarith : (xy.2 : ℝ) ≤ (B : ℝ))
    intro θ
    unfold Sec3.RN_hat
    rw [map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [finsum_eq_sum_of_support_subset _ (hsupp p (1 - θ)),
      finsum_eq_sum_of_support_subset _ (hsupp p θ), map_sum]
    refine Finset.sum_congr rfl fun xy _ => ?_
    split_ifs
    · rw [map_mul, Complex.conj_ofReal, heChar_one_sub]
    · simp
  let f : ℝ → ℂ := fun θ =>
    (Sec3.majorWeight P N θ : ℂ) * Sec3.RN_hat v Υ P N θ * eChar (-((n : ℝ) * θ))
  have hf_symm : ∀ θ : ℝ, f (1 - θ) = starRingEnd ℂ (f θ) := by
    intro θ
    dsimp only [f]
    rw [hmaj_symm θ, hRN_symm θ]
    have he_n : eChar (-((n : ℝ) * (1 - θ))) = starRingEnd ℂ (eChar (-((n : ℝ) * θ))) := by
      rw [show -((n : ℝ) * (1 - θ)) = ((-n : ℤ) : ℝ) + (-(-((n : ℝ) * θ))) by push_cast; ring,
        heChar_add, heChar_int, one_mul, hconj_eChar]
    rw [he_n, map_mul, map_mul, Complex.conj_ofReal]
  have hconj_eq : starRingEnd ℂ (Sec3.MN v Υ P N n) = Sec3.MN v Υ P N n := by
    change starRingEnd ℂ (∫ θ in (0 : ℝ)..1, f θ) = ∫ θ in (0 : ℝ)..1, f θ
    calc starRingEnd ℂ (∫ θ in (0 : ℝ)..1, f θ)
        = starRingEnd ℂ (∫ θ in Set.Ioc (0 : ℝ) 1, f θ) := by
            rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      _ = ∫ θ in Set.Ioc (0 : ℝ) 1, starRingEnd ℂ (f θ) := integral_conj.symm
      _ = ∫ θ in (0 : ℝ)..1, starRingEnd ℂ (f θ) := by
            rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      _ = ∫ θ in (0 : ℝ)..1, f (1 - θ) := by
            refine intervalIntegral.integral_congr fun θ _ => (hf_symm θ).symm
      _ = ∫ θ in (1 - (1 : ℝ))..(1 - 0), f θ := intervalIntegral.integral_comp_sub_left f 1
      _ = ∫ θ in (0 : ℝ)..1, f θ := by norm_num
  have him := congrArg Complex.im hconj_eq
  rw [Complex.conj_im] at him
  linarith

section Sec6bUnfoldHelpers

private theorem hatFn_neg (x : ℝ) : Sec3.hatFn (-x) = Sec3.hatFn x := by
  unfold Sec3.hatFn
  rw [sub_neg_eq_add, ← sub_eq_add_neg, min_comm]

private theorem continuous_hatFn : Continuous Sec3.hatFn := by
  unfold Sec3.hatFn
  exact continuous_const.max ((continuous_const.add continuous_id).min (continuous_const.sub continuous_id))

private theorem continuous_eChar : Continuous eChar := by
  unfold eChar
  exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

private theorem eChar_add (x y : ℝ) : eChar (x + y) = eChar x * eChar y := by
  unfold eChar
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

private theorem eChar_int (k : ℤ) : eChar (k : ℝ) = 1 := by
  unfold eChar
  rw [show 2 * (Real.pi : ℂ) * Complex.I * ((k : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) by
    push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I k

private theorem norm_eChar (x : ℝ) : ‖eChar x‖ = 1 := by
  unfold eChar
  have h : 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private theorem hatFn_eq_zero_of_one_le_abs {x : ℝ} (hx : 1 ≤ |x|) : Sec3.hatFn x = 0 := by
  unfold Sec3.hatFn
  apply max_eq_left
  rcases le_or_gt 0 x with h | h
  · rw [abs_of_nonneg h] at hx
    exact le_trans (min_le_right _ _) (by linarith)
  · rw [abs_of_neg h] at hx
    exact le_trans (min_le_left _ _) (by linarith)

private theorem abs_lt_one_of_hatFn_ne_zero {x : ℝ} (hx : Sec3.hatFn x ≠ 0) : |x| < 1 := by
  by_contra h
  push Not at h
  exact hx (hatFn_eq_zero_of_one_le_abs h)

private theorem continuous_finset_sum_complex {ι : Type} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa only [Finset.sum_empty] using continuous_const
  | insert a s ha ih =>
    have hfa : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : Continuous (fun x => ∑ i ∈ s, f i x) :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hfun]
    exact hfa.add hfs

private theorem intervalIntegral_finset_sum_complex {ι : Type} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    (∫ θ in (0 : ℝ)..1, ∑ i ∈ s, f i θ) = ∑ i ∈ s, ∫ θ in (0 : ℝ)..1, f i θ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hfa : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : Continuous (fun x => ∑ i ∈ s, f i x) :=
      continuous_finset_sum_complex s f fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [intervalIntegral.integral_add (hfa.intervalIntegrable 0 1) (hfs.intervalIntegrable 0 1),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private theorem integral_hatFn_mul_eChar {a : ℝ} (ha : 0 < a) (t : ℝ) :
    (∫ β : ℝ, (Sec3.hatFn (a * β) : ℂ) * eChar (β * t)) =
      ((a⁻¹ * Sec3.hatFnFT (t / a) : ℝ) : ℂ) := by
  have h1 : (∫ β : ℝ, (Sec3.hatFn (a * β) : ℂ) * eChar (β * t)) =
      ∫ β : ℝ, (fun x : ℝ => (Sec3.hatFn x : ℂ) * eChar (x * (t / a))) (a * β) := by
    congr 1; funext β
    dsimp only
    have hmul : a * β * (t / a) = β * t := by field_simp [ha.ne']
    rw [hmul]
  rw [h1, MeasureTheory.Measure.integral_comp_mul_left
    (fun x : ℝ => (Sec3.hatFn x : ℂ) * eChar (x * (t / a))) a]
  rw [abs_of_pos (inv_pos.mpr ha)]
  have h2 : (∫ x : ℝ, (Sec3.hatFn x : ℂ) * eChar (x * (t / a))) =
      ∫ x : ℝ, (Sec3.hatFn x : ℂ) * eChar (-(x * (t / a))) := by
    rw [← MeasureTheory.integral_neg_eq_self
      (f := fun x : ℝ => (Sec3.hatFn x : ℂ) * eChar (x * (t / a)))]
    congr 1; funext x
    rw [hatFn_neg, neg_mul]
  rw [h2, Sec3.hatFnFT_eq_integral (t / a), Complex.real_smul, Complex.ofReal_mul]

private theorem sum_integral_hatFn_unfold {a : ℝ} (ha : 0 < a) {q r : ℕ}
    (hq : 1 ≤ q) (hr : r < q) (k : ℤ) (L : ℕ) (hL : a⁻¹ + 1 < (L : ℝ)) :
    (∑ m ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
      ∫ θ in (0 : ℝ)..1,
        (Sec3.hatFn (a * (θ + (m : ℝ) - (r : ℝ) / (q : ℝ))) : ℂ) * eChar (θ * (k : ℝ))) =
      eqChar q ((r : ℤ) * k) *
        ∫ β : ℝ, (Sec3.hatFn (a * β) : ℂ) * eChar (β * (k : ℝ)) := by
  let g : ℝ → ℂ := fun u =>
    (Sec3.hatFn (a * (u - (r : ℝ) / (q : ℝ))) : ℂ) * eChar (u * (k : ℝ))
  have hg_cont : Continuous g := by
    refine (Complex.continuous_ofReal.comp (continuous_hatFn.comp ?_)).mul
      (continuous_eChar.comp (continuous_id.mul continuous_const))
    exact continuous_const.mul (continuous_id.sub continuous_const)
  have hterm : ∀ m : ℤ,
      (∫ θ in (0 : ℝ)..1,
        (Sec3.hatFn (a * (θ + (m : ℝ) - (r : ℝ) / (q : ℝ))) : ℂ) * eChar (θ * (k : ℝ))) =
        ∫ u in (m : ℝ)..((m : ℝ) + 1), g u := by
    intro m
    have hcongr : ∀ θ : ℝ,
        (Sec3.hatFn (a * (θ + (m : ℝ) - (r : ℝ) / (q : ℝ))) : ℂ) * eChar (θ * (k : ℝ)) =
          g (θ + (m : ℝ)) := by
      intro θ
      dsimp only [g]
      congr 1
      have harg : (θ + (m : ℝ)) * (k : ℝ) = θ * (k : ℝ) + ((m * k : ℤ) : ℝ) := by
        push_cast; ring
      rw [harg, eChar_add, eChar_int, mul_one]
    simp_rw [hcongr]
    simpa only [zero_add, add_comm (1 : ℝ) (m : ℝ)] using
      intervalIntegral.integral_comp_add_right g (m : ℝ) (a := (0 : ℝ)) (b := 1)
  have hsum_eq :
      (∑ m ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), ∫ u in (m : ℝ)..((m : ℝ) + 1), g u) =
        ∑ j ∈ Finset.range (2 * L + 1),
          ∫ u in (-(L : ℝ) + (j : ℝ))..(-(L : ℝ) + ((j + 1 : ℕ) : ℝ)), g u := by
    refine Finset.sum_bij (fun m _ => (m + (L : ℤ)).toNat) ?_ ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_Icc] at hm
      rw [Finset.mem_range]; omega
    · intro m₁ hm₁ m₂ hm₂ h
      rw [Finset.mem_Icc] at hm₁ hm₂
      omega
    · intro j hj
      rw [Finset.mem_range] at hj
      refine ⟨(j : ℤ) - (L : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro m hm
      rw [Finset.mem_Icc] at hm
      have hcast : (((m + (L : ℤ)).toNat : ℕ) : ℝ) = (m : ℝ) + (L : ℝ) := by
        have hz : (((m + (L : ℤ)).toNat : ℕ) : ℤ) = m + (L : ℤ) := by omega
        exact_mod_cast hz
      have h1 : -(L : ℝ) + (((m + (L : ℤ)).toNat : ℕ) : ℝ) = (m : ℝ) := by linarith
      have h2 : -(L : ℝ) + (((m + (L : ℤ)).toNat + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by
        push_cast; linarith
      rw [h1, h2]
  have hadj :
      (∑ j ∈ Finset.range (2 * L + 1),
        ∫ u in (-(L : ℝ) + (j : ℝ))..(-(L : ℝ) + ((j + 1 : ℕ) : ℝ)), g u) =
        ∫ u in (-(L : ℝ))..((L : ℝ) + 1), g u := by
    have h := intervalIntegral.sum_integral_adjacent_intervals
      (μ := MeasureTheory.volume)
      (f := g) (a := fun j : ℕ => -(L : ℝ) + (j : ℝ)) (n := 2 * L + 1)
      (fun j _ => hg_cont.intervalIntegrable _ _)
    have h0 : -(L : ℝ) + ((0 : ℕ) : ℝ) = -(L : ℝ) := by simp
    have h1 : -(L : ℝ) + ((2 * L + 1 : ℕ) : ℝ) = (L : ℝ) + 1 := by push_cast; ring
    simpa only [h0, h1] using h
  have hfull : (∫ u in (-(L : ℝ))..((L : ℝ) + 1), g u) = ∫ u : ℝ, g u := by
    have hle : -(L : ℝ) ≤ (L : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) L]
    rw [intervalIntegral.integral_of_le hle]
    apply MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
    intro u hu
    by_contra hne
    dsimp only [g] at hne
    have hhat_ne : Sec3.hatFn (a * (u - (r : ℝ) / (q : ℝ))) ≠ 0 := by
      intro h0; apply hne; simp [h0]
    have habs := abs_lt_one_of_hatFn_ne_zero hhat_ne
    rw [abs_mul, abs_of_pos ha] at habs
    have hdiff : |u - (r : ℝ) / (q : ℝ)| < a⁻¹ := by
      have := mul_lt_mul_of_pos_left habs (inv_pos.mpr ha)
      rwa [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul, mul_one] at this
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hrq_nonneg : (0 : ℝ) ≤ (r : ℝ) / (q : ℝ) := by positivity
    have hrq_le : (r : ℝ) / (q : ℝ) ≤ 1 := by
      rw [div_le_one hq_pos]
      exact_mod_cast hr.le
    have hu_mem : u ∈ Set.Ioc (-(L : ℝ)) ((L : ℝ) + 1) := by
      rw [abs_lt] at hdiff
      exact ⟨by linarith, by linarith⟩
    exact hu hu_mem
  calc (∑ m ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
          ∫ θ in (0 : ℝ)..1,
            (Sec3.hatFn (a * (θ + (m : ℝ) - (r : ℝ) / (q : ℝ))) : ℂ) * eChar (θ * (k : ℝ)))
      = ∑ m ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), ∫ u in (m : ℝ)..((m : ℝ) + 1), g u :=
        Finset.sum_congr rfl fun m _ => hterm m
    _ = ∫ u : ℝ, g u := by rw [hsum_eq, hadj, hfull]
    _ = ∫ β : ℝ, g (β + (r : ℝ) / (q : ℝ)) :=
        (MeasureTheory.integral_add_right_eq_self g ((r : ℝ) / (q : ℝ))).symm
    _ = ∫ β : ℝ, eqChar q ((r : ℤ) * k) *
          ((Sec3.hatFn (a * β) : ℂ) * eChar (β * (k : ℝ))) := by
        congr 1; funext β
        dsimp only [g]
        rw [add_sub_cancel_right]
        have he : eChar ((β + (r : ℝ) / (q : ℝ)) * (k : ℝ)) =
            eqChar q ((r : ℤ) * k) * eChar (β * (k : ℝ)) := by
          unfold eqChar
          rw [show (β + (r : ℝ) / (q : ℝ)) * (k : ℝ) =
              (((r : ℤ) * k : ℤ) : ℝ) / (q : ℝ) + β * (k : ℝ) by push_cast; ring, eChar_add]
        rw [he]; ring
    _ = eqChar q ((r : ℤ) * k) * ∫ β : ℝ, (Sec3.hatFn (a * β) : ℂ) * eChar (β * (k : ℝ)) :=
        MeasureTheory.integral_const_mul _ _

private theorem unfold_major_integral (v : Fin 4 → ℤ) (hF : descartesForm v = 0)
    (Υ : Sec3.SmoothWeight) (P : Sec3.CircleParams) {N : ℝ} (hN : 0 < N) (n : ℤ)
    (W : ℤ × ℤ → ℝ)
    (hW : ∀ xy : ℤ × ℤ,
      Υ (2 * (xy.1 : ℝ) / Sec3.paramX N) * Υ ((xy.2 : ℝ) / Sec3.paramX N) = 0 → W xy = 0) :
    (∫ θ in (0 : ℝ)..1,
      (Sec3.majorWeight P N θ : ℂ) *
        (∑ p ∈ Sec3.familyPairs v P N,
          ∑ᶠ xy : ℤ × ℤ, ((W xy : ℝ) : ℂ) *
            eChar (θ * ((Sec5b.tag v p).eval (2 * xy.1) xy.2 : ℝ))) *
        eChar (-((n : ℝ) * θ))) =
      ∑ᶠ xy : ℤ × ℤ, ((W xy : ℝ) : ℂ) * majorTermXY v P N xy.1 xy.2 n := by
  have hXpos : 0 < Sec3.paramX N := Real.rpow_pos_of_pos hN _
  have hTpos : 0 < Sec3.paramT N := Real.rpow_pos_of_pos hN _
  have hQ0pos : 0 < P.Q₀ N := Real.rpow_pos_of_pos hTpos _
  have hK0pos : 0 < P.K₀ N := sq_pos_of_pos hQ0pos
  have ha_pos : 0 < N / P.K₀ N := div_pos hN hK0pos
  set B : ℤ := ⌈2 * Sec3.paramX N⌉
  let S : Finset (ℤ × ℤ) := Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B
  have hB : 2 * Sec3.paramX N ≤ (B : ℝ) := Int.le_ceil _
  have hW_supp : ∀ xy : ℤ × ℤ, W xy ≠ 0 → xy ∈ S := by
    intro xy hxy
    have hwne : Υ (2 * (xy.1 : ℝ) / Sec3.paramX N) * Υ ((xy.2 : ℝ) / Sec3.paramX N) ≠ 0 :=
      fun h0 => hxy (hW xy h0)
    have hxmem := Υ.tsupport_subset
      (subset_tsupport _ (Function.mem_support.mpr (left_ne_zero_of_mul hwne)))
    have hymem := Υ.tsupport_subset
      (subset_tsupport _ (Function.mem_support.mpr (right_ne_zero_of_mul hwne)))
    have hx1 : 1 * Sec3.paramX N ≤ 2 * (xy.1 : ℝ) := (le_div_iff₀ hXpos).mp hxmem.1
    have hx2 : 2 * (xy.1 : ℝ) ≤ 2 * Sec3.paramX N := (div_le_iff₀ hXpos).mp hxmem.2
    have hy1 : 1 * Sec3.paramX N ≤ (xy.2 : ℝ) := (le_div_iff₀ hXpos).mp hymem.1
    have hy2 : (xy.2 : ℝ) ≤ 2 * Sec3.paramX N := (div_le_iff₀ hXpos).mp hymem.2
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    exact ⟨⟨by exact_mod_cast (by linarith : (-(B : ℝ)) ≤ (xy.1 : ℝ)),
            by exact_mod_cast (by linarith : (xy.1 : ℝ) ≤ (B : ℝ))⟩,
           ⟨by exact_mod_cast (by linarith : (-(B : ℝ)) ≤ (xy.2 : ℝ)),
            by exact_mod_cast (by linarith : (xy.2 : ℝ) ≤ (B : ℝ))⟩⟩
  let L : ℕ := ⌈P.K₀ N / N⌉₊ + 2
  have hL : (N / P.K₀ N)⁻¹ + 1 < (L : ℝ) := by
    have hinv : (N / P.K₀ N)⁻¹ = P.K₀ N / N := inv_div N (P.K₀ N)
    have hceil : P.K₀ N / N ≤ (⌈P.K₀ N / N⌉₊ : ℝ) := Nat.le_ceil _
    rw [hinv]
    dsimp only [L]; push_cast; linarith
  have hmaj_eq : ∀ θ ∈ Set.uIcc (0 : ℝ) 1,
      (Sec3.majorWeight P N θ : ℂ) =
        ∑ q ∈ Finset.Ico 1 ⌈P.Q₀ N⌉₊, ∑ r ∈ Finset.range q with Nat.Coprime r q,
          ∑ m ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
            (Sec3.hatFn (N / P.K₀ N * (θ + (m : ℝ) - (r : ℝ) / (q : ℝ))) : ℂ) := by
    intro θ hθ
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hθ
    unfold Sec3.majorWeight
    push_cast
    refine Finset.sum_congr rfl fun q hq => Finset.sum_congr rfl fun r hr => ?_
    have hq1 : 1 ≤ q := (Finset.mem_Ico.mp hq).1
    have hrlt : r < q := (Finset.mem_range.mp (Finset.mem_filter.mp hr).1)
    have hsupp_m : (Function.support fun m : ℤ =>
        Sec3.hatFn (N / P.K₀ N * (θ + (m : ℝ) - (r : ℝ) / (q : ℝ)))) ⊆
        (Finset.Icc (-(L : ℤ)) (L : ℤ) : Set ℤ) := by
      intro m hm
      rw [Function.mem_support] at hm
      have habs := abs_lt_one_of_hatFn_ne_zero hm
      rw [abs_mul, abs_of_pos ha_pos] at habs
      have hdiff : |θ + (m : ℝ) - (r : ℝ) / (q : ℝ)| < P.K₀ N / N := by
        have hmul := mul_lt_mul_of_pos_left habs (inv_pos.mpr ha_pos)
        rw [← mul_assoc, inv_mul_cancel₀ ha_pos.ne', one_mul, mul_one, inv_div] at hmul
        exact hmul
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
      have hrq0 : (0 : ℝ) ≤ (r : ℝ) / (q : ℝ) := by positivity
      have hrq1 : (r : ℝ) / (q : ℝ) ≤ 1 := (div_le_one hq_pos).mpr (by exact_mod_cast hrlt.le)
      rw [abs_lt] at hdiff
      have hceil : P.K₀ N / N ≤ (⌈P.K₀ N / N⌉₊ : ℝ) := Nat.le_ceil _
      have hm1 : (-(L : ℝ)) ≤ (m : ℝ) := by dsimp only [L]; push_cast; linarith [hθ.1, hθ.2]
      have hm2 : (m : ℝ) ≤ (L : ℝ) := by dsimp only [L]; push_cast; linarith [hθ.1, hθ.2]
      exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by exact_mod_cast hm1, by exact_mod_cast hm2⟩)
    rw [finsum_eq_sum_of_support_subset _ hsupp_m, Complex.ofReal_sum]
  have hinner_eq : ∀ (p : Gamma × Gamma) (θ : ℝ),
      (∑ᶠ xy : ℤ × ℤ, ((W xy : ℝ) : ℂ) *
        eChar (θ * ((Sec5b.tag v p).eval (2 * xy.1) xy.2 : ℝ))) =
        ∑ xy ∈ S, ((W xy : ℝ) : ℂ) *
          eChar (θ * ((Sec5b.tag v p).eval (2 * xy.1) xy.2 : ℝ)) := by
    intro p θ
    refine finsum_eq_sum_of_support_subset _ fun xy hxy => ?_
    rw [Function.mem_support] at hxy
    exact Finset.mem_coe.mpr (hW_supp xy (fun h0 => hxy (by simp [h0])))
  have hrhs_eq :
      (∑ᶠ xy : ℤ × ℤ, ((W xy : ℝ) : ℂ) * majorTermXY v P N xy.1 xy.2 n) =
        ∑ xy ∈ S, ((W xy : ℝ) : ℂ) * majorTermXY v P N xy.1 xy.2 n := by
    refine finsum_eq_sum_of_support_subset _ fun xy hxy => ?_
    rw [Function.mem_support] at hxy
    exact Finset.mem_coe.mpr (hW_supp xy (fun h0 => hxy (by simp [h0])))
  rw [hrhs_eq]
  let term : ℤ × ℤ → ℕ → ℕ → Gamma × Gamma → ℤ → ℝ → ℂ :=
    fun xy q r p m θ =>
      ((W xy : ℝ) : ℂ) *
        ((Sec3.hatFn (N / P.K₀ N * (θ + (m : ℝ) - (r : ℝ) / (q : ℝ))) : ℂ) *
          eChar (θ * (((Sec5b.tag v p).eval (2 * xy.1) xy.2 - n : ℤ) : ℝ)))
  have hterm_cont : ∀ xy q r p m, Continuous (term xy q r p m) := fun xy q r p m => by
    refine continuous_const.mul ((Complex.continuous_ofReal.comp (continuous_hatFn.comp ?_)).mul
      (continuous_eChar.comp (continuous_id.mul continuous_const)))
    exact continuous_const.mul ((continuous_id.add continuous_const).sub continuous_const)
  have hint_congr :
      (∫ θ in (0 : ℝ)..1,
        (Sec3.majorWeight P N θ : ℂ) *
          (∑ p ∈ Sec3.familyPairs v P N,
            ∑ᶠ xy : ℤ × ℤ, ((W xy : ℝ) : ℂ) *
              eChar (θ * ((Sec5b.tag v p).eval (2 * xy.1) xy.2 : ℝ))) *
          eChar (-((n : ℝ) * θ))) =
        ∫ θ in (0 : ℝ)..1,
          ∑ xy ∈ S, ∑ q ∈ Finset.Ico 1 ⌈P.Q₀ N⌉₊, ∑ r ∈ Finset.range q with Nat.Coprime r q,
            ∑ p ∈ Sec3.familyPairs v P N, ∑ m ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
              term xy q r p m θ := by
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [hmaj_eq θ hθ]
    simp_rw [hinner_eq]
    rw [Finset.sum_comm (s := Sec3.familyPairs v P N) (t := S)]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun xy _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp only [term]
    have he : eChar (θ * ((Sec5b.tag v p).eval (2 * xy.1) xy.2 : ℝ)) * eChar (-((n : ℝ) * θ)) =
        eChar (θ * (((Sec5b.tag v p).eval (2 * xy.1) xy.2 - n : ℤ) : ℝ)) := by
      rw [← eChar_add]; congr 1; push_cast; ring
    calc (Sec3.hatFn (N / P.K₀ N * (θ + (m : ℝ) - (r : ℝ) / (q : ℝ))) : ℂ) *
          (((W xy : ℝ) : ℂ) * eChar (θ * ((Sec5b.tag v p).eval (2 * xy.1) xy.2 : ℝ))) *
          eChar (-((n : ℝ) * θ))
        = ((W xy : ℝ) : ℂ) *
            ((Sec3.hatFn (N / P.K₀ N * (θ + (m : ℝ) - (r : ℝ) / (q : ℝ))) : ℂ) *
              (eChar (θ * ((Sec5b.tag v p).eval (2 * xy.1) xy.2 : ℝ)) * eChar (-((n : ℝ) * θ)))) := by
          ring
      _ = ((W xy : ℝ) : ℂ) *
            ((Sec3.hatFn (N / P.K₀ N * (θ + (m : ℝ) - (r : ℝ) / (q : ℝ))) : ℂ) *
              eChar (θ * (((Sec5b.tag v p).eval (2 * xy.1) xy.2 - n : ℤ) : ℝ))) := by
          rw [he]
  rw [hint_congr]
  rw [intervalIntegral_finset_sum_complex S _ (fun xy _ => continuous_finset_sum_complex _ _ fun q _ =>
      continuous_finset_sum_complex _ _ fun r _ => continuous_finset_sum_complex _ _ fun p _ =>
        continuous_finset_sum_complex _ _ fun m _ => hterm_cont xy q r p m)]
  refine Finset.sum_congr rfl fun xy _ => ?_
  unfold majorTermXY
  rw [Finset.mul_sum]
  rw [intervalIntegral_finset_sum_complex (Finset.Ico 1 ⌈P.Q₀ N⌉₊) _ (fun q _ =>
      continuous_finset_sum_complex _ _ fun r _ => continuous_finset_sum_complex _ _ fun p _ =>
        continuous_finset_sum_complex _ _ fun m _ => hterm_cont xy q r p m)]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hq1 : 1 ≤ q := (Finset.mem_Ico.mp hq).1
  rw [Finset.mul_sum]
  rw [intervalIntegral_finset_sum_complex _ _ (fun r _ => continuous_finset_sum_complex _ _ fun p _ =>
      continuous_finset_sum_complex _ _ fun m _ => hterm_cont xy q r p m)]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hrlt : r < q := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
  rw [Finset.mul_sum]
  rw [intervalIntegral_finset_sum_complex _ _ (fun p _ => continuous_finset_sum_complex _ _ fun m _ =>
      hterm_cont xy q r p m)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [intervalIntegral_finset_sum_complex _ _ (fun m _ => hterm_cont xy q r p m)]
  have hpull :
      (∑ m ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), ∫ θ in (0 : ℝ)..1, term xy q r p m θ) =
        ((W xy : ℝ) : ℂ) * ∑ m ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
          ∫ θ in (0 : ℝ)..1,
            (Sec3.hatFn (N / P.K₀ N * (θ + (m : ℝ) - (r : ℝ) / (q : ℝ))) : ℂ) *
              eChar (θ * (((Sec5b.tag v p).eval (2 * xy.1) xy.2 - n : ℤ) : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    exact intervalIntegral.integral_const_mul _ _
  rw [hpull, sum_integral_hatFn_unfold ha_pos hq1 hrlt _ L hL]
  have hinner : stdInner (wVec xy.1 xy.2) (vGamma v (p.1 * p.2)) =
      (Sec5b.tag v p).eval (2 * xy.1) xy.2 :=
    stdInner_wVec_eq_frakFGamma hF (p.1 * p.2) xy.1 xy.2
  rw [hinner]

end Sec6bUnfoldHelpers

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
  let W : ℤ × ℤ → ℝ := fun xy =>
    if Int.gcd (2 * xy.1) xy.2 = 1 then
      Υ (2 * (xy.1 : ℝ) / Sec3.paramX N) * Υ ((xy.2 : ℝ) / Sec3.paramX N)
    else 0
  have hW : ∀ xy, Υ (2 * (xy.1 : ℝ) / Sec3.paramX N) * Υ ((xy.2 : ℝ) / Sec3.paramX N) = 0 →
      W xy = 0 := fun xy h0 => by dsimp only [W]; split_ifs <;> simp [h0]
  have h := unfold_major_integral v hF Υ P hN n W hW
  have hlhs : Sec3.MN v Υ P N n =
      ∫ θ in (0 : ℝ)..1,
        (Sec3.majorWeight P N θ : ℂ) *
          (∑ p ∈ Sec3.familyPairs v P N,
            ∑ᶠ xy : ℤ × ℤ, ((W xy : ℝ) : ℂ) *
              eChar (θ * ((Sec5b.tag v p).eval (2 * xy.1) xy.2 : ℝ))) *
          eChar (-((n : ℝ) * θ)) := by
    unfold Sec3.MN Sec3.RN_hat
    congr 1; funext θ; congr 2; refine Finset.sum_congr rfl fun p _ => finsum_congr fun xy => ?_
    dsimp only [W]; split_ifs <;> simp
  have hrhs : (∑ᶠ xy : ℤ × ℤ, ((W xy : ℝ) : ℂ) * majorTermXY v P N xy.1 xy.2 n) =
      ∑ᶠ xy : ℤ × ℤ,
        if Int.gcd (2 * xy.1) xy.2 = 1 then
          ((Υ (2 * (xy.1 : ℝ) / Sec3.paramX N) * Υ ((xy.2 : ℝ) / Sec3.paramX N) : ℝ) : ℂ) *
            majorTermXY v P N xy.1 xy.2 n
        else 0 := by
    refine finsum_congr fun xy => ?_
    dsimp only [W]; split_ifs <;> simp
  rw [hlhs, h, hrhs]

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
  let W : ℤ × ℤ → ℝ := fun xy =>
    Υ (2 * (xy.1 : ℝ) / Sec3.paramX N) * Υ ((xy.2 : ℝ) / Sec3.paramX N) *
      ∑ u ∈ (Int.gcd (2 * xy.1) xy.2).divisors with ((u : ℕ) : ℝ) < P.U N,
        (ArithmeticFunction.moebius u : ℝ)
  have hW : ∀ xy, Υ (2 * (xy.1 : ℝ) / Sec3.paramX N) * Υ ((xy.2 : ℝ) / Sec3.paramX N) = 0 →
      W xy = 0 := fun xy h0 => by dsimp only [W]; rw [h0, zero_mul]
  exact unfold_major_integral v hF Υ P hN n W hW

section Sec6bBasicHelpers

private theorem swapCoord_isPrimitive {v₀ : Fin 4 → ℤ} (hv₀ : IsPrimitiveQuadruple v₀)
    (j : Fin 4) : IsPrimitiveQuadruple (Sec3.swapCoord j v₀) := by
  intro d hd
  apply hv₀ d
  intro i
  have h := hd (Equiv.swap j 3 i)
  simpa [Sec3.swapCoord] using h

private theorem swapCoord_descartesForm_zero {v₀ : Fin 4 → ℤ} (hv₀ : descartesForm v₀ = 0)
    (j : Fin 4) : descartesForm (Sec3.swapCoord j v₀) = 0 := by
  rw [Sec3.descartesForm_swapCoord, hv₀]

private theorem hatFnFT_le_one (y : ℝ) : Sec3.hatFnFT y ≤ 1 := by
  unfold Sec3.hatFnFT
  split_ifs with h
  · exact le_rfl
  · have hpiy : Real.pi * y ≠ 0 := mul_ne_zero Real.pi_pos.ne' h
    have habs : |Real.sin (Real.pi * y) / (Real.pi * y)| ≤ 1 := by
      rw [abs_div, div_le_one (abs_pos.mpr hpiy)]
      exact Real.abs_sin_le_abs
    nlinarith [sq_abs (Real.sin (Real.pi * y) / (Real.pi * y)),
      abs_nonneg (Real.sin (Real.pi * y) / (Real.pi * y))]

private theorem hatFnFT_le_inv_nine_mul_sq {y : ℝ} (hy : y ≠ 0) :
    Sec3.hatFnFT y ≤ 1 / (9 * y ^ 2) := by
  unfold Sec3.hatFnFT
  simp only [hy, ↓reduceIte]
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hy2 : 0 < y ^ 2 := sq_pos_of_ne_zero hy
  have hsin2 : Real.sin (Real.pi * y) ^ 2 ≤ 1 := by
    nlinarith [Real.sin_sq_le_one (Real.pi * y)]
  rw [div_pow, mul_pow]
  have hden : 9 * y ^ 2 ≤ Real.pi ^ 2 * y ^ 2 :=
    mul_le_mul_of_nonneg_right (by nlinarith) hy2.le
  calc Real.sin (Real.pi * y) ^ 2 / (Real.pi ^ 2 * y ^ 2)
      ≤ 1 / (Real.pi ^ 2 * y ^ 2) :=
        div_le_div_of_nonneg_right hsin2 (by positivity)
    _ ≤ 1 / (9 * y ^ 2) :=
        one_div_le_one_div_of_le (by positivity) hden

private theorem sum_inv_sq_Icc_le (m R : ℕ) (hm : 2 ≤ m) :
    ∑ j ∈ Finset.Icc m R, (1 : ℝ) / (j : ℝ) ^ 2 ≤ 1 / ((m : ℝ) - 1) := by
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  by_cases hR : R < m
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    positivity
  · have htele : ∀ k : ℕ,
        ∑ j ∈ Finset.Icc m (m + k), (1 : ℝ) / (j : ℝ) ^ 2 ≤
          1 / ((m : ℝ) - 1) - 1 / ((m + k : ℕ) : ℝ) := by
      intro k
      induction k with
      | zero =>
        simp only [Nat.add_zero, Finset.Icc_self, Finset.sum_singleton]
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        have hstep : (1 : ℝ) / (m : ℝ) ^ 2 ≤ 1 / ((m : ℝ) - 1) - 1 / (m : ℝ) := by
          rw [div_sub_div _ _ hm1_pos.ne' hm_pos.ne']
          have hnum : 1 * (m : ℝ) - ((m : ℝ) - 1) * 1 = 1 := by ring
          rw [hnum]
          exact one_div_le_one_div_of_le (mul_pos hm1_pos hm_pos) (by nlinarith)
        exact hstep
      | succ k ih =>
        have hsplit : Finset.Icc m (m + (k + 1)) =
            insert (m + k + 1) (Finset.Icc m (m + k)) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
        have hj1_pos : (0 : ℝ) < ((m + k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + k)
        have hj2_pos : (0 : ℝ) < ((m + k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + k + 1)
        have hcast : ((m + k + 1 : ℕ) : ℝ) = ((m + k : ℕ) : ℝ) + 1 := by push_cast; ring
        have hstep : (1 : ℝ) / ((m + k + 1 : ℕ) : ℝ) ^ 2 ≤
            1 / ((m + k : ℕ) : ℝ) - 1 / ((m + k + 1 : ℕ) : ℝ) := by
          rw [div_sub_div _ _ hj1_pos.ne' hj2_pos.ne']
          have hnum : 1 * ((m + k + 1 : ℕ) : ℝ) - ((m + k : ℕ) : ℝ) * 1 = 1 := by linarith
          rw [hnum]
          exact one_div_le_one_div_of_le (mul_pos hj1_pos hj2_pos) (by nlinarith)
        have hadd : m + (k + 1) = m + k + 1 := by omega
        rw [hadd]
        linarith
    have hRk : R = m + (R - m) := by omega
    rw [hRk]
    have hle := htele (R - m)
    have hpos : (0 : ℝ) ≤ 1 / ((m + (R - m) : ℕ) : ℝ) := by positivity
    linarith

private theorem sum_inv_sq_Ico_le_two (M : ℕ) :
    ∑ j ∈ Finset.Ico 1 M, (1 : ℝ) / (j : ℝ) ^ 2 ≤ 2 := by
  rcases le_or_gt M 1 with hM | hM
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]; norm_num
  · have hsplit : Finset.Ico 1 M = insert 1 (Finset.Icc 2 (M - 1)) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    have htail := sum_inv_sq_Icc_le 2 (M - 1) le_rfl
    norm_num at htail ⊢
    linarith

end Sec6bBasicHelpers

section Sec6bSliceHelpers

private theorem cRam_eq_sum_divisors_ite (q : ℕ) (hq : 1 ≤ q) (t : ℤ) :
    cRam q t = ∑ d ∈ q.divisors,
      if (d : ℤ) ∣ t then (d : ℤ) * (ArithmeticFunction.moebius (q / d) : ℤ) else 0 := by
  unfold cRam
  rw [ArithmeticFunction.ramanujanSum_apply, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext d
  have hq0 : q ≠ 0 := by omega
  have hgcd0 : Nat.gcd q t.natAbs ≠ 0 := Nat.gcd_ne_zero_left hq0
  simp only [Nat.mem_divisors, Finset.mem_filter, Nat.dvd_gcd_iff, Int.natCast_dvd]
  exact ⟨fun ⟨⟨h1, h2⟩, _⟩ => ⟨⟨h1, hq0⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ => ⟨⟨h1, h2⟩, hgcd0⟩⟩

private noncomputable def orbitSlice (v w : Fin 4 → ℤ) (n : ℤ) (d : ℕ) (hd : 1 ≤ d) :
    Finset (Fin 4 → ZMod d) :=
  letI : NeZero d := ⟨Nat.one_le_iff_ne_zero.mp hd⟩
  (orbitModFinset v d hd).filter fun z =>
    ∑ i : Fin 4, (w i : ZMod d) * z i = (n : ZMod d)

private theorem card_orbitSlice_congr (v w : Fin 4 → ℤ) (n : ℤ) {d₁ d₂ : ℕ}
    (h : d₁ = d₂) (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) :
    (orbitSlice v w n d₁ hd₁).card = (orbitSlice v w n d₂ hd₂).card := by
  subst h; rfl

private def vecCastMod {d q : ℕ} (hdq : d ∣ q) (u : Fin 4 → ZMod q) : Fin 4 → ZMod d :=
  fun i => ZMod.castHom hdq (ZMod d) (u i)

private theorem vecCastMod_orbitMap (v : Fin 4 → ℤ) {d q : ℕ} (hdq : d ∣ q) (γ : Gamma) :
    vecCastMod hdq (orbitMap v q γ) = orbitMap v d γ := by
  funext i
  dsimp only [vecCastMod]
  rw [nc_orbitMap_apply_eq_cast, nc_orbitMap_apply_eq_cast, map_intCast]

private theorem vecCastMod_mulVec {d q : ℕ} (hdq : d ∣ q) (γ : Gamma) (u : Fin 4 → ZMod q) :
    vecCastMod hdq ((Sec2.reduceMod q γ).val.mulVec u) =
      (Sec2.reduceMod d γ).val.mulVec (vecCastMod hdq u) := by
  funext i
  dsimp only [vecCastMod, Matrix.mulVec, dotProduct]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, Sec2.reduceMod_apply_val, Sec2.reduceMod_apply_val]
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom, map_intCast]

private theorem card_fiber_orbitModFinset (v : Fin 4 → ℤ) {d q : ℕ} (hd : 1 ≤ d) (hq : 1 ≤ q)
    (hdq : d ∣ q) (z : Fin 4 → ZMod d) (hz : z ∈ orbitModFinset v d hd) :
    ((orbitModFinset v q hq).filter fun u => vecCastMod hdq u = z).card *
      (orbitModFinset v d hd).card = (orbitModFinset v q hq).card := by
  classical
  let z₀ : Fin 4 → ZMod d := orbitMap v d 1
  have hconst : ∀ z' ∈ orbitModFinset v d hd,
      ((orbitModFinset v q hq).filter fun u => vecCastMod hdq u = z').card =
        ((orbitModFinset v q hq).filter fun u => vecCastMod hdq u = z₀).card := by
    intro z' hz'
    obtain ⟨γ, rfl⟩ := (mem_orbitModFinset_iff v d hd z').mp hz'
    refine Finset.card_bij
      (fun u _ => (Sec2.reduceMod q γ⁻¹).val.mulVec u)
      (fun u hu => ?_) (fun u₁ _ u₂ _ h => ?_) (fun u hu => ?_)
    · rw [Finset.mem_filter] at hu ⊢
      obtain ⟨hu_orb, hu_proj⟩ := hu
      obtain ⟨η, rfl⟩ := (mem_orbitModFinset_iff v q hq u).mp hu_orb
      have hmul : (Sec2.reduceMod q γ⁻¹).val.mulVec (orbitMap v q η) = orbitMap v q (γ⁻¹ * η) := by
        unfold orbitMap
        rw [map_mul, Units.val_mul, Matrix.mulVec_mulVec]
      refine ⟨(mem_orbitModFinset_iff v q hq _).mpr ⟨γ⁻¹ * η, hmul.symm⟩, ?_⟩
      rw [vecCastMod_mulVec, hu_proj]
      unfold orbitMap z₀
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul, inv_mul_cancel]
      rfl
    · have h1 := congrArg ((Sec2.reduceMod q γ).val.mulVec) h
      simp only [Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one,
        Units.val_one, Matrix.one_mulVec] at h1
      exact h1
    · rw [Finset.mem_filter] at hu
      obtain ⟨hu_orb, hu_proj⟩ := hu
      obtain ⟨η, rfl⟩ := (mem_orbitModFinset_iff v q hq u).mp hu_orb
      refine ⟨(Sec2.reduceMod q γ).val.mulVec (orbitMap v q η), ?_, ?_⟩
      · rw [Finset.mem_filter]
        have hmul : (Sec2.reduceMod q γ).val.mulVec (orbitMap v q η) = orbitMap v q (γ * η) := by
          unfold orbitMap
          rw [map_mul, Units.val_mul, Matrix.mulVec_mulVec]
        refine ⟨(mem_orbitModFinset_iff v q hq _).mpr ⟨γ * η, hmul.symm⟩, ?_⟩
        rw [vecCastMod_mulVec, hu_proj]
        unfold z₀ orbitMap
        rw [map_one, Units.val_one, Matrix.one_mulVec]
      · simp only [Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one,
          Units.val_one, Matrix.one_mulVec]
  have hmaps : ∀ u ∈ orbitModFinset v q hq, vecCastMod hdq u ∈ orbitModFinset v d hd := by
    intro u hu
    obtain ⟨γ, rfl⟩ := (mem_orbitModFinset_iff v q hq u).mp hu
    rw [vecCastMod_orbitMap]
    exact (mem_orbitModFinset_iff v d hd _).mpr ⟨γ, rfl⟩
  have hsum : (orbitModFinset v q hq).card =
      ∑ z' ∈ orbitModFinset v d hd,
        ((orbitModFinset v q hq).filter fun u => vecCastMod hdq u = z').card :=
    Finset.card_eq_sum_card_fiberwise hmaps
  rw [hsum, Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm, hconst z hz]

private theorem localTerm_eq_sum_divisors_slice (v w : Fin 4 → ℤ) (n : ℤ) (q : ℕ) (hq : 1 ≤ q) :
    localTerm v w n q =
      ∑ d ∈ q.divisors,
        if hd : 1 ≤ d then
          ((d : ℝ) * (ArithmeticFunction.moebius (q / d) : ℝ)) *
            ((orbitSlice v w n d hd).card : ℝ) / ((orbitModFinset v d hd).card : ℝ)
        else 0 := by
  classical
  have : NeZero q := ⟨Nat.one_le_iff_ne_zero.mp hq⟩
  simp only [localTerm, hq, ↓reduceDIte]
  have hO_ne : ((orbitModFinset v q hq).card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr (orbitModFinset_nonempty v q hq)).ne'
  have hinner : ∀ u ∈ orbitModFinset v q hq,
      (cRam q ((∑ i : Fin 4, (w i : ZMod q) * u i - (n : ZMod q)).val : ℤ) : ℝ) =
        ∑ d ∈ q.divisors,
          if hd : 1 ≤ d then
            if hdq : d ∣ q then
              if vecCastMod hdq u ∈ orbitSlice v w n d hd then
                (d : ℝ) * (ArithmeticFunction.moebius (q / d) : ℝ)
              else 0
            else 0
          else 0 := by
    intro u hu
    rw [cRam_eq_sum_divisors_ite q hq, Int.cast_sum]
    refine Finset.sum_congr rfl fun d hd_mem => ?_
    have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd_mem
    have hdq : d ∣ q := Nat.dvd_of_mem_divisors hd_mem
    simp only [hd1, hdq, ↓reduceDIte]
    have hiff : ((d : ℤ) ∣ ((∑ i : Fin 4, (w i : ZMod q) * u i - (n : ZMod q)).val : ℤ)) ↔
        vecCastMod hdq u ∈ orbitSlice v w n d hd1 := by
      have hcast_val :
          ((((∑ i : Fin 4, (w i : ZMod q) * u i - (n : ZMod q)).val : ℤ)) : ZMod d) =
            (∑ i : Fin 4, (w i : ZMod d) * vecCastMod hdq u i) - (n : ZMod d) := by
        have h1 : ((((∑ i : Fin 4, (w i : ZMod q) * u i - (n : ZMod q)).val : ℤ)) : ZMod d) =
            ZMod.castHom hdq (ZMod d)
              ((((∑ i : Fin 4, (w i : ZMod q) * u i - (n : ZMod q)).val : ℤ)) : ZMod q) := by
          rw [map_intCast]
        rw [h1, Int.cast_natCast, ZMod.natCast_zmod_val, map_sub, map_sum, map_intCast]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, map_intCast]; rfl
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hcast_val, sub_eq_zero]
      have horb_d : vecCastMod hdq u ∈ orbitModFinset v d hd1 := by
        obtain ⟨γ, rfl⟩ := (mem_orbitModFinset_iff v q hq u).mp hu
        rw [vecCastMod_orbitMap]
        exact (mem_orbitModFinset_iff v d hd1 _).mpr ⟨γ, rfl⟩
      simp only [orbitSlice, Finset.mem_filter, horb_d, true_and]
    split_ifs with h1 h2 h2
    · push_cast; rfl
    · exact absurd (hiff.mp h1) h2
    · exact absurd (hiff.mpr h2) h1
    · simp
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd_mem => ?_
  have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd_mem
  have hdq : d ∣ q := Nat.dvd_of_mem_divisors hd_mem
  simp only [hd1, hdq, ↓reduceDIte]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard_eq :
      ((orbitModFinset v q hq).filter fun u => vecCastMod hdq u ∈ orbitSlice v w n d hd1).card *
        (orbitModFinset v d hd1).card =
        (orbitSlice v w n d hd1).card * (orbitModFinset v q hq).card := by
    have hfib : ((orbitModFinset v q hq).filter fun u =>
        vecCastMod hdq u ∈ orbitSlice v w n d hd1).card =
        ∑ z ∈ orbitSlice v w n d hd1,
          ((orbitModFinset v q hq).filter fun u => vecCastMod hdq u = z).card := by
      have h1 := Finset.card_eq_sum_card_fiberwise
        (s := (orbitModFinset v q hq).filter fun u => vecCastMod hdq u ∈ orbitSlice v w n d hd1)
        (t := orbitSlice v w n d hd1) (f := vecCastMod hdq)
        (fun u hu => (Finset.mem_filter.mp hu).2)
      rw [h1]
      refine Finset.sum_congr rfl fun z hz => ?_
      congr 1; ext u
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨⟨hu, _⟩, heq⟩ => ⟨hu, heq⟩, fun ⟨hu, heq⟩ => ⟨⟨hu, heq ▸ hz⟩, heq⟩⟩
    rw [hfib, Finset.sum_mul]
    have hterm : ∀ z ∈ orbitSlice v w n d hd1,
        ((orbitModFinset v q hq).filter fun u => vecCastMod hdq u = z).card *
          (orbitModFinset v d hd1).card = (orbitModFinset v q hq).card := fun z hz =>
      card_fiber_orbitModFinset v hd1 hq hdq z (Finset.mem_filter.mp hz).1
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  have hOd_ne : ((orbitModFinset v d hd1).card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr (orbitModFinset_nonempty v d hd1)).ne'
  have hcardR :
      (((orbitModFinset v q hq).filter fun u =>
        vecCastMod hdq u ∈ orbitSlice v w n d hd1).card : ℝ) *
        ((orbitModFinset v d hd1).card : ℝ) =
        ((orbitSlice v w n d hd1).card : ℝ) * ((orbitModFinset v q hq).card : ℝ) := by
    exact_mod_cast hcard_eq
  rw [show ((orbitModFinset v q hq).card : ℝ)⁻¹ *
      ((((orbitModFinset v q hq).filter fun u =>
        vecCastMod hdq u ∈ orbitSlice v w n d hd1).card : ℝ) *
        ((d : ℝ) * (ArithmeticFunction.moebius (q / d) : ℝ))) =
      ((d : ℝ) * (ArithmeticFunction.moebius (q / d) : ℝ)) *
        (((orbitModFinset v q hq).filter fun u =>
          vecCastMod hdq u ∈ orbitSlice v w n d hd1).card : ℝ) /
        ((orbitModFinset v q hq).card : ℝ) by ring]
  rw [div_eq_div_iff hO_ne hOd_ne]
  linear_combination ((d : ℝ) * (ArithmeticFunction.moebius (q / d) : ℝ)) * hcardR

private theorem card_orbitSlice_mul_le (v w : Fin 4 → ℤ) (n : ℤ) {d₁ d₂ : ℕ}
    (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) (hcop : Nat.Coprime d₁ d₂) :
    (orbitSlice v w n (d₁ * d₂) (Nat.mul_pos hd₁ hd₂)).card ≤
      (orbitSlice v w n d₁ hd₁).card * (orbitSlice v w n d₂ hd₂).card := by
  have : NeZero d₁ := ⟨by omega⟩
  have : NeZero d₂ := ⟨by omega⟩
  have : NeZero (d₁ * d₂) := ⟨(Nat.mul_pos hd₁ hd₂).ne'⟩
  rw [← Finset.card_product]
  refine Finset.card_le_card_of_injOn
    (fun z => (vecCastMod (dvd_mul_right d₁ d₂) z, vecCastMod (dvd_mul_left d₂ d₁) z))
    (fun z hz => ?_) (fun z₁ _ z₂ _ heq => ?_)
  · simp only [orbitSlice, Finset.mem_filter, Finset.mem_coe] at hz
    obtain ⟨hz_orb, hz_eq⟩ := hz
    obtain ⟨γ, rfl⟩ := (mem_orbitModFinset_iff v (d₁ * d₂) _ z).mp hz_orb
    rw [Finset.mem_coe, Finset.mem_product]
    have hproj : ∀ {d : ℕ} (hd : 1 ≤ d) (hdq : d ∣ d₁ * d₂),
        vecCastMod hdq (orbitMap v (d₁ * d₂) γ) ∈ orbitSlice v w n d hd := by
      intro d hd hdq
      simp only [orbitSlice, Finset.mem_filter]
      refine ⟨by rw [vecCastMod_orbitMap]; exact (mem_orbitModFinset_iff v d hd _).mpr ⟨γ, rfl⟩, ?_⟩
      have hmap := congrArg (ZMod.castHom hdq (ZMod d)) hz_eq
      rw [map_sum, map_intCast] at hmap
      rw [← hmap]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_intCast]; rfl
    exact ⟨hproj hd₁ (dvd_mul_right d₁ d₂), hproj hd₂ (dvd_mul_left d₂ d₁)⟩
  · dsimp only at heq
    funext i
    have h1 : ZMod.castHom (dvd_mul_right d₁ d₂) (ZMod d₁) (z₁ i - z₂ i) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact congrFun (congrArg Prod.fst heq) i
    have h2 : ZMod.castHom (dvd_mul_left d₂ d₁) (ZMod d₂) (z₁ i - z₂ i) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact congrFun (congrArg Prod.snd heq) i
    have hd1_dvd : d₁ ∣ (z₁ i - z₂ i).val := by
      rw [← ZMod.natCast_eq_zero_iff]
      have := h1
      rw [← ZMod.natCast_zmod_val (z₁ i - z₂ i), map_natCast] at this
      exact this
    have hd2_dvd : d₂ ∣ (z₁ i - z₂ i).val := by
      rw [← ZMod.natCast_eq_zero_iff]
      have := h2
      rw [← ZMod.natCast_zmod_val (z₁ i - z₂ i), map_natCast] at this
      exact this
    have hd12 : d₁ * d₂ ∣ (z₁ i - z₂ i).val := hcop.mul_dvd_of_dvd_of_dvd hd1_dvd hd2_dvd
    have hzero : z₁ i - z₂ i = 0 := by
      rw [← ZMod.natCast_zmod_val (z₁ i - z₂ i), ZMod.natCast_eq_zero_iff]
      exact hd12
    exact sub_eq_zero.mp hzero

private theorem isPrimitive_vGamma {v : Fin 4 → ℤ} (hprim : IsPrimitiveQuadruple v) (γ : Gamma) :
    IsPrimitiveQuadruple (vGamma v γ) := by
  intro d hd
  apply hprim d
  intro i
  have hinv : v = (γ⁻¹).val.val.mulVec (vGamma v γ) := by
    unfold vGamma
    rw [Matrix.mulVec_mulVec, show (γ⁻¹).val.val * γ.val.val = 1 from γ.val.inv_val,
      Matrix.one_mulVec]
  rw [hinv]
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (hd j) _

private theorem card_sq_eq_le_two {p : ℕ} [Fact p.Prime] (c : ZMod p) :
    (Finset.univ.filter fun b : ZMod p => b ^ 2 = c).card ≤ 2 := by
  by_cases hne : (Finset.univ.filter fun b : ZMod p => b ^ 2 = c).Nonempty
  · obtain ⟨b₀, hb₀⟩ := hne
    have hb₀_sq : b₀ ^ 2 = c := (Finset.mem_filter.mp hb₀).2
    have hsub : (Finset.univ.filter fun b : ZMod p => b ^ 2 = c) ⊆ ({b₀, -b₀} : Finset (ZMod p)) := by
      intro b hb
      have hb_sq : b ^ 2 = b₀ ^ 2 := (Finset.mem_filter.mp hb).2.trans hb₀_sq.symm
      have hfac : (b - b₀) * (b + b₀) = 0 := by linear_combination hb_sq
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact Finset.mem_insert.mpr (Or.inl (sub_eq_zero.mp h1))
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (eq_neg_of_add_eq_zero_left h2)))
    exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le 2

private theorem card_odd_base_le {p : ℕ} [Fact p.Prime] (s t n : ZMod p) :
    (Finset.univ.filter fun x : ZMod p × ZMod p × ZMod p =>
      x.1 * x.2.2 - x.2.1 ^ 2 =
        (x.1 * s ^ 2 + 2 * x.2.1 * s * t + x.2.2 * t ^ 2 - n) ^ 2).card ≤ p ^ 2 + p := by
  have hp : p.Prime := Fact.out
  have hcount_std : ∀ (u c : ZMod p),
      (Finset.univ.filter fun y : ZMod p × ZMod p × ZMod p =>
        y.1 * y.2.2 = y.2.1 ^ 2 + (u * (y.1 - c)) ^ 2).card ≤ p ^ 2 + p := by
    intro u c
    let S := Finset.univ.filter fun y : ZMod p × ZMod p × ZMod p =>
      y.1 * y.2.2 = y.2.1 ^ 2 + (u * (y.1 - c)) ^ 2
    rw [← Finset.card_filter_add_card_filter_not (s := S) (p := fun y => y.1 = 0)]
    have h1 : (S.filter fun y => y.1 = 0).card ≤ 2 * p := by
      let B := Finset.univ.filter fun b : ZMod p => b ^ 2 = -(u * (0 - c)) ^ 2
      have hcardB : B.card ≤ 2 := card_sq_eq_le_two _
      have hle : (S.filter fun y => y.1 = 0).card ≤ (B ×ˢ (Finset.univ : Finset (ZMod p))).card := by
        refine Finset.card_le_card_of_injOn (fun y => (y.2.1, y.2.2)) ?_ ?_
        · intro y hy
          simp only [S, B, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
            Finset.mem_univ, true_and, and_true] at hy ⊢
          rcases hy with ⟨heq, hy1⟩
          rw [hy1, zero_mul] at heq
          linear_combination -heq
        · intro y₁ hy₁ y₂ hy₂ heq
          dsimp only at heq
          simp only [Finset.mem_coe, Finset.mem_filter] at hy₁ hy₂
          exact Prod.ext (hy₁.2.trans hy₂.2.symm)
            (Prod.ext (congrArg Prod.fst heq) (congrArg Prod.snd heq))
      rw [Finset.card_product, Finset.card_univ, ZMod.card] at hle
      exact le_trans hle (Nat.mul_le_mul_right p hcardB)
    have h2 : (S.filter fun y => ¬ y.1 = 0).card ≤ (p - 1) * p := by
      let A := (Finset.univ : Finset (ZMod p)).filter (fun a => a ≠ 0)
      have hcardA : A.card = p - 1 := by
        have h1 : A = Finset.univ.erase (0 : ZMod p) := by ext a; simp [A]
        rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
      have hle : (S.filter fun y => ¬ y.1 = 0).card ≤ (A ×ˢ (Finset.univ : Finset (ZMod p))).card := by
        refine Finset.card_le_card_of_injOn (fun y => (y.1, y.2.1)) ?_ ?_
        · intro y hy
          simp only [A, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
            Finset.mem_univ, true_and, and_true] at hy ⊢
          exact hy.2
        · intro y₁ hy₁ y₂ hy₂ heq
          obtain ⟨ha, hb⟩ := Prod.mk.inj heq
          simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hy₁ hy₂
          have hc : y₁.2.2 = y₂.2.2 := by
            apply mul_left_cancel₀ hy₁.2
            rw [hy₁.1, ha, hb, ← hy₂.1]
          exact Prod.ext ha (Prod.ext hb hc)
      rw [Finset.card_product, hcardA, Finset.card_univ, ZMod.card] at hle
      exact hle
    have hp1 : 1 ≤ p := hp.one_le
    have hsum : 2 * p + (p - 1) * p = p ^ 2 + p := by zify [hp1]; ring
    omega
  by_cases hs : s ≠ 0
  · let T := Finset.univ.filter fun y : ZMod p × ZMod p × ZMod p =>
      y.1 * y.2.2 = y.2.1 ^ 2 + (s * (y.1 - n)) ^ 2
    have hle : (Finset.univ.filter fun x : ZMod p × ZMod p × ZMod p =>
        x.1 * x.2.2 - x.2.1 ^ 2 =
          (x.1 * s ^ 2 + 2 * x.2.1 * s * t + x.2.2 * t ^ 2 - n) ^ 2).card ≤ T.card := by
      refine Finset.card_le_card_of_injOn
        (fun x => (x.1 * s ^ 2 + 2 * x.2.1 * s * t + x.2.2 * t ^ 2, x.2.1 * s + x.2.2 * t, x.2.2))
        ?_ ?_
      · intro x hx
        simp only [T, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        linear_combination s ^ 2 * hx
      · intro x₁ _ x₂ _ heq
        dsimp only at heq
        have h3 : x₁.2.2 = x₂.2.2 := congrArg (fun z => z.2.2) heq
        have h2' : x₁.2.1 * s + x₁.2.2 * t = x₂.2.1 * s + x₂.2.2 * t :=
          congrArg (fun z => z.2.1) heq
        have h2 : x₁.2.1 = x₂.2.1 := by
          apply mul_right_cancel₀ hs
          rw [h3] at h2'
          exact add_right_cancel h2'
        have h1' : x₁.1 * s ^ 2 + 2 * x₁.2.1 * s * t + x₁.2.2 * t ^ 2 =
            x₂.1 * s ^ 2 + 2 * x₂.2.1 * s * t + x₂.2.2 * t ^ 2 := congrArg Prod.fst heq
        have h1 : x₁.1 = x₂.1 := by
          apply mul_right_cancel₀ (pow_ne_zero 2 hs)
          rw [h2, h3] at h1'
          linear_combination h1'
        exact Prod.ext h1 (Prod.ext h2 h3)
    exact le_trans hle (hcount_std s n)
  · push Not at hs
    by_cases ht : t ≠ 0
    · let T := Finset.univ.filter fun y : ZMod p × ZMod p × ZMod p =>
        y.1 * y.2.2 = y.2.1 ^ 2 + (t * (y.1 - n)) ^ 2
      have hle : (Finset.univ.filter fun x : ZMod p × ZMod p × ZMod p =>
          x.1 * x.2.2 - x.2.1 ^ 2 =
            (x.1 * s ^ 2 + 2 * x.2.1 * s * t + x.2.2 * t ^ 2 - n) ^ 2).card ≤ T.card := by
        refine Finset.card_le_card_of_injOn
          (fun x => (x.2.2 * t ^ 2, x.2.1 * t, x.1)) ?_ ?_
        · intro x hx
          simp only [T, hs, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          linear_combination t ^ 2 * hx
        · intro x₁ _ x₂ _ heq
          dsimp only at heq
          have h1 : x₁.1 = x₂.1 := congrArg (fun z => z.2.2) heq
          have h2 : x₁.2.1 = x₂.2.1 := mul_right_cancel₀ ht (congrArg (fun z => z.2.1) heq)
          have h3 : x₁.2.2 = x₂.2.2 :=
            mul_right_cancel₀ (pow_ne_zero 2 ht) (congrArg Prod.fst heq)
          exact Prod.ext h1 (Prod.ext h2 h3)
      exact le_trans hle (hcount_std t n)
    · push Not at ht
      let S := Finset.univ.filter fun x : ZMod p × ZMod p × ZMod p =>
        x.1 * x.2.2 - x.2.1 ^ 2 =
          (x.1 * s ^ 2 + 2 * x.2.1 * s * t + x.2.2 * t ^ 2 - n) ^ 2
      change S.card ≤ p ^ 2 + p
      rw [← Finset.card_filter_add_card_filter_not (s := S) (p := fun x => x.1 = 0)]
      have h1 : (S.filter fun x => x.1 = 0).card ≤ 2 * p := by
        let B := Finset.univ.filter fun b : ZMod p => b ^ 2 = -n ^ 2
        have hle : (S.filter fun x => x.1 = 0).card ≤
            (B ×ˢ (Finset.univ : Finset (ZMod p))).card := by
          refine Finset.card_le_card_of_injOn (fun x => (x.2.1, x.2.2)) ?_ ?_
          · intro x hx
            simp only [S, B, hs, ht, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
              Finset.mem_univ, true_and, and_true] at hx ⊢
            rcases hx with ⟨heq, hx1⟩
            rw [hx1] at heq
            linear_combination -heq
          · intro x₁ hx₁ x₂ hx₂ heq
            dsimp only at heq
            simp only [Finset.mem_coe, Finset.mem_filter] at hx₁ hx₂
            exact Prod.ext (hx₁.2.trans hx₂.2.symm)
              (Prod.ext (congrArg Prod.fst heq) (congrArg Prod.snd heq))
        rw [Finset.card_product, Finset.card_univ, ZMod.card] at hle
        exact le_trans hle (Nat.mul_le_mul_right p (card_sq_eq_le_two _))
      have h2 : (S.filter fun x => ¬ x.1 = 0).card ≤ (p - 1) * p := by
        let A := (Finset.univ : Finset (ZMod p)).filter (fun a => a ≠ 0)
        have hcardA : A.card = p - 1 := by
          have : A = Finset.univ.erase (0 : ZMod p) := by ext a; simp [A]
          rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
        have hle : (S.filter fun x => ¬ x.1 = 0).card ≤
            (A ×ˢ (Finset.univ : Finset (ZMod p))).card := by
          refine Finset.card_le_card_of_injOn (fun x => (x.1, x.2.1)) ?_ ?_
          · intro x hx
            simp only [A, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
              Finset.mem_univ, true_and, and_true] at hx ⊢
            exact hx.2
          · intro x₁ hx₁ x₂ hx₂ heq
            obtain ⟨ha, hb⟩ := Prod.mk.inj heq
            simp only [S, hs, ht, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
              true_and] at hx₁ hx₂
            have hc : x₁.2.2 = x₂.2.2 := by
              apply mul_left_cancel₀ hx₁.2
              have he1 : x₁.1 * x₁.2.2 = x₁.2.1 ^ 2 + n ^ 2 := by linear_combination hx₁.1
              have he2 : x₂.1 * x₂.2.2 = x₂.2.1 ^ 2 + n ^ 2 := by linear_combination hx₂.1
              rw [he1, ha, hb, ← he2]
            exact Prod.ext ha (Prod.ext hb hc)
        rw [Finset.card_product, hcardA, Finset.card_univ, ZMod.card] at hle
        exact hle
      have hp1 : 1 ≤ p := hp.one_le
      have hsum : 2 * p + (p - 1) * p = p ^ 2 + p := by zify [hp1]; ring
      omega

private theorem card_linear_eq_le_sq {p : ℕ} [Fact p.Prime] (c₁ c₂ c₃ d : ZMod p)
    (hne : c₁ ≠ 0 ∨ c₂ ≠ 0 ∨ c₃ ≠ 0) :
    (Finset.univ.filter fun h : ZMod p × ZMod p × ZMod p =>
      c₁ * h.1 + c₂ * h.2.1 + c₃ * h.2.2 = d).card ≤ p ^ 2 := by
  have hcard : ((Finset.univ : Finset (ZMod p)) ×ˢ (Finset.univ : Finset (ZMod p))).card = p ^ 2 := by
    rw [Finset.card_product, Finset.card_univ, ZMod.card]; ring
  rw [← hcard]
  rcases hne with h1 | h2 | h3
  · refine Finset.card_le_card_of_injOn (fun h => (h.2.1, h.2.2))
      (fun _ _ => Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩))
      (fun x hx y hy heq => ?_)
    dsimp only at heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    have h2 : x.2.1 = y.2.1 := congrArg Prod.fst heq
    have h3 : x.2.2 = y.2.2 := congrArg Prod.snd heq
    have h1' : x.1 = y.1 := mul_left_cancel₀ h1 (by rw [h2, h3] at hx; linear_combination hx - hy)
    exact Prod.ext h1' (Prod.ext h2 h3)
  · refine Finset.card_le_card_of_injOn (fun h => (h.1, h.2.2))
      (fun _ _ => Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩))
      (fun x hx y hy heq => ?_)
    obtain ⟨h1, h3⟩ := Prod.mk.inj heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    have h2' : x.2.1 = y.2.1 := mul_left_cancel₀ h2 (by rw [h1, h3] at hx; linear_combination hx - hy)
    exact Prod.ext h1 (Prod.ext h2' h3)
  · refine Finset.card_le_card_of_injOn (fun h => (h.1, h.2.1))
      (fun _ _ => Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩))
      (fun x hx y hy heq => ?_)
    obtain ⟨h1, h2⟩ := Prod.mk.inj heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    have h3' : x.2.2 = y.2.2 := mul_left_cancel₀ h3 (by rw [h1, h2] at hx; linear_combination hx - hy)
    exact Prod.ext h1 (Prod.ext h2 h3')

private theorem zmod_pow_val_decomp {p j : ℕ} [NeZero p]
    (a : ZMod (p ^ (j + 1))) (b : ZMod (p ^ j))
    (hab : ZMod.castHom (pow_dvd_pow p (Nat.le_succ j)) (ZMod (p ^ j)) a = b) :
    (a.val : ℤ) = (b.val : ℤ) + ((p ^ j : ℕ) : ℤ) * ((a.val / p ^ j : ℕ) : ℤ) := by
  have : NeZero (p ^ j) := ⟨pow_ne_zero j (NeZero.ne p)⟩
  have hmod : a.val % p ^ j = b.val := by
    rw [← hab]
    have h1 : ((a.val : ℕ) : ZMod (p ^ j)) =
        ZMod.castHom (pow_dvd_pow p (Nat.le_succ j)) (ZMod (p ^ j)) a := by
      rw [← map_natCast (ZMod.castHom (pow_dvd_pow p (Nat.le_succ j)) (ZMod (p ^ j))) a.val,
        ZMod.natCast_zmod_val]
    rw [← h1, ZMod.val_natCast]
  have hdiv : p ^ j * (a.val / p ^ j) + b.val = a.val := by
    rw [← hmod]; exact Nat.div_add_mod a.val (p ^ j)
  have hz : ((p ^ j : ℕ) : ℤ) * ((a.val / p ^ j : ℕ) : ℤ) + (b.val : ℤ) = (a.val : ℤ) := by
    exact_mod_cast hdiv
  linarith

private theorem zmod_pow_eq_of_cast_and_div {p j : ℕ} [NeZero p]
    (a₁ a₂ : ZMod (p ^ (j + 1))) (b : ZMod (p ^ j))
    (h1 : ZMod.castHom (pow_dvd_pow p (Nat.le_succ j)) (ZMod (p ^ j)) a₁ = b)
    (h2 : ZMod.castHom (pow_dvd_pow p (Nat.le_succ j)) (ZMod (p ^ j)) a₂ = b)
    (hq : ((a₁.val / p ^ j : ℕ) : ZMod p) = ((a₂.val / p ^ j : ℕ) : ZMod p)) :
    a₁ = a₂ := by
  have : NeZero (p ^ j) := ⟨pow_ne_zero j (NeZero.ne p)⟩
  have : NeZero (p ^ (j + 1)) := ⟨pow_ne_zero (j + 1) (NeZero.ne p)⟩
  have hlt1 : a₁.val / p ^ j < p := by
    have hlt : a₁.val < p ^ j * p := Nat.lt_of_lt_of_eq (ZMod.val_lt a₁) (pow_succ p j)
    exact Nat.div_lt_of_lt_mul hlt
  have hlt2 : a₂.val / p ^ j < p := by
    have hlt : a₂.val < p ^ j * p := Nat.lt_of_lt_of_eq (ZMod.val_lt a₂) (pow_succ p j)
    exact Nat.div_lt_of_lt_mul hlt
  have hq_eq : a₁.val / p ^ j = a₂.val / p ^ j := by
    have := congrArg ZMod.val hq
    rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at this
    exact this
  have hmod_eq : ∀ a : ZMod (p ^ (j + 1)),
      ZMod.castHom (pow_dvd_pow p (Nat.le_succ j)) (ZMod (p ^ j)) a = b →
      a.val % p ^ j = b.val := by
    intro a ha
    rw [← ha]
    have hc : ((a.val : ℕ) : ZMod (p ^ j)) =
        ZMod.castHom (pow_dvd_pow p (Nat.le_succ j)) (ZMod (p ^ j)) a := by
      rw [← map_natCast (ZMod.castHom (pow_dvd_pow p (Nat.le_succ j)) (ZMod (p ^ j))) a.val,
        ZMod.natCast_zmod_val]
    rw [← hc, ZMod.val_natCast]
  have hm1 := hmod_eq a₁ h1
  have hm2 := hmod_eq a₂ h2
  have d1 := Nat.div_add_mod a₁.val (p ^ j)
  have d2 := Nat.div_add_mod a₂.val (p ^ j)
  exact ZMod.val_injective _ (by rw [← d1, ← d2, hq_eq, hm1, hm2])

private def oddG (s t n A B C : ℤ) : ℤ :=
  A * C - B ^ 2 - (A * s ^ 2 + 2 * B * s * t + C * t ^ 2 - n) ^ 2

private theorem oddG_shift (s t n A B C h₁ h₂ h₃ M : ℤ) :
    let a := A * s ^ 2 + 2 * B * s * t + C * t ^ 2 - n
    oddG s t n (A + M * h₁) (B + M * h₂) (C + M * h₃) =
      oddG s t n A B C +
        M * ((C - 2 * a * s ^ 2) * h₁ + (-2 * B - 4 * a * s * t) * h₂ +
          (A - 2 * a * t ^ 2) * h₃) +
        M ^ 2 * (h₁ * h₃ - h₂ ^ 2 - (h₁ * s ^ 2 + 2 * h₂ * s * t + h₃ * t ^ 2) ^ 2) := by
  dsimp only [oddG]
  ring

private def oddSol (s t n : ℤ) (p : ℕ) [Fact p.Prime] (j : ℕ) :
    Finset (ZMod (p ^ j) × ZMod (p ^ j) × ZMod (p ^ j)) :=
  letI : NeZero (p ^ j) := ⟨pow_ne_zero j (Fact.out : p.Prime).ne_zero⟩
  Finset.univ.filter fun x =>
    x.1 * x.2.2 - x.2.1 ^ 2 =
      (x.1 * (s : ZMod (p ^ j)) ^ 2 + 2 * x.2.1 * (s : ZMod (p ^ j)) * (t : ZMod (p ^ j)) +
        x.2.2 * (t : ZMod (p ^ j)) ^ 2 - (n : ZMod (p ^ j))) ^ 2 ∧
    ¬ (p ∣ x.1.val ∧ p ∣ x.2.1.val ∧ p ∣ x.2.2.val ∧ (p : ℤ) ∣ n)

private theorem card_oddSol_step (s t n : ℤ) {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (j : ℕ) (hj1 : 1 ≤ j) :
    (oddSol s t n p (j + 1)).card ≤ p ^ 2 * (oddSol s t n p j).card := by
  have hp : p.Prime := Fact.out
  have hdvd_pow : p ^ j ∣ p ^ (j + 1) := pow_dvd_pow p (Nat.le_succ j)
  have : NeZero (p ^ j) := ⟨pow_ne_zero j hp.ne_zero⟩
  have : NeZero (p ^ (j + 1)) := ⟨pow_ne_zero (j + 1) hp.ne_zero⟩
  let π : ZMod (p ^ (j + 1)) × ZMod (p ^ (j + 1)) × ZMod (p ^ (j + 1)) →
      ZMod (p ^ j) × ZMod (p ^ j) × ZMod (p ^ j) :=
    fun x => (ZMod.castHom hdvd_pow (ZMod (p ^ j)) x.1,
              ZMod.castHom hdvd_pow (ZMod (p ^ j)) x.2.1,
              ZMod.castHom hdvd_pow (ZMod (p ^ j)) x.2.2)
  have hmaps : ∀ x ∈ oddSol s t n p (j + 1), π x ∈ oddSol s t n p j := by
    intro x hx
    simp only [oddSol, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    constructor
    · have hmap := congrArg (ZMod.castHom hdvd_pow (ZMod (p ^ j))) hx.1
      simpa only [π, map_sub, map_add, map_mul, map_pow, map_ofNat, map_intCast] using hmap
    · intro hdiv
      apply hx.2
      have hval_dvd : ∀ a : ZMod (p ^ (j + 1)),
          p ∣ (ZMod.castHom hdvd_pow (ZMod (p ^ j)) a).val → p ∣ a.val := by
        intro a ha
        have hp_dvd_pj : p ∣ p ^ j := dvd_pow_self p (by omega)
        have h1 : ((ZMod.castHom hdvd_pow (ZMod (p ^ j)) a).val : ZMod p) = 0 :=
          (ZMod.natCast_eq_zero_iff _ p).mpr ha
        have h2 : (a.val : ZMod p) = 0 := by
          have hcomp : ZMod.castHom hp_dvd_pj (ZMod p) (ZMod.castHom hdvd_pow (ZMod (p ^ j)) a) =
              ZMod.castHom (dvd_trans hp_dvd_pj hdvd_pow) (ZMod p) a := by
            rw [← RingHom.comp_apply, ZMod.castHom_comp]
          rw [← ZMod.natCast_zmod_val (ZMod.castHom hdvd_pow (ZMod (p ^ j)) a),
            map_natCast, h1] at hcomp
          rw [← ZMod.natCast_zmod_val a, map_natCast] at hcomp
          exact hcomp.symm
        exact (ZMod.natCast_eq_zero_iff _ p).mp h2
      exact ⟨hval_dvd _ hdiv.1, hval_dvd _ hdiv.2.1, hval_dvd _ hdiv.2.2.1, hdiv.2.2.2⟩
  have hfiber : ∀ y ∈ oddSol s t n p j,
      ((oddSol s t n p (j + 1)).filter fun x => π x = y).card ≤ p ^ 2 := by
    intro y hy
    simp only [oddSol, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    let A₀ : ℤ := (y.1.val : ℤ)
    let B₀ : ℤ := (y.2.1.val : ℤ)
    let C₀ : ℤ := (y.2.2.val : ℤ)
    have hG0_dvd : ((p ^ j : ℕ) : ℤ) ∣ oddG s t n A₀ B₀ C₀ := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      dsimp only [oddG, A₀, B₀, C₀]
      push_cast
      simp only [ZMod.natCast_zmod_val]
      exact sub_eq_zero.mpr hy.1
    obtain ⟨r, hr⟩ := hG0_dvd
    let a₀ : ℤ := A₀ * s ^ 2 + 2 * B₀ * s * t + C₀ * t ^ 2 - n
    let g₁ : ℤ := C₀ - 2 * a₀ * s ^ 2
    let g₂ : ℤ := -2 * B₀ - 4 * a₀ * s * t
    let g₃ : ℤ := A₀ - 2 * a₀ * t ^ 2
    have hgrad_ne : (g₁ : ZMod p) ≠ 0 ∨ (g₂ : ZMod p) ≠ 0 ∨ (g₃ : ZMod p) ≠ 0 := by
      by_contra hall
      push Not at hall
      obtain ⟨hg1, hg2, hg3⟩ := hall
      have h2ne : (2 : ZMod p) ≠ 0 := by
        intro h20
        have h2dvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h20)
        have hle : p ≤ 2 := Nat.le_of_dvd (by decide) h2dvd
        have hge : 2 ≤ p := hp.two_le
        omega
      have hC_eq : (C₀ : ZMod p) = 2 * (a₀ : ZMod p) * (s : ZMod p) ^ 2 := by
        dsimp only [g₁] at hg1; push_cast at hg1; linear_combination hg1
      have hA_eq : (A₀ : ZMod p) = 2 * (a₀ : ZMod p) * (t : ZMod p) ^ 2 := by
        dsimp only [g₃] at hg3; push_cast at hg3; linear_combination hg3
      have hB_eq : (B₀ : ZMod p) = -2 * (a₀ : ZMod p) * (s : ZMod p) * (t : ZMod p) := by
        dsimp only [g₂] at hg2; push_cast at hg2
        have h2B : (2 : ZMod p) * ((B₀ : ZMod p) + 2 * (a₀ : ZMod p) * (s : ZMod p) * (t : ZMod p)) = 0 := by
          linear_combination -hg2
        rcases mul_eq_zero.mp h2B with h0 | h0
        · exact absurd h0 h2ne
        · linear_combination h0
      have hp_dvd_G : (p : ℤ) ∣ oddG s t n A₀ B₀ C₀ :=
        dvd_trans (Int.ofNat_dvd.mpr (dvd_pow_self p (by omega))) ⟨r, hr⟩
      have hG_modp : (oddG s t n A₀ B₀ C₀ : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hp_dvd_G
      have ha_sq : ((a₀ : ZMod p)) ^ 2 = 0 := by
        dsimp only [oddG] at hG_modp
        have ha_cast : (a₀ : ZMod p) = (A₀ : ZMod p) * (s : ZMod p) ^ 2 +
            2 * (B₀ : ZMod p) * (s : ZMod p) * (t : ZMod p) +
            (C₀ : ZMod p) * (t : ZMod p) ^ 2 - (n : ZMod p) := by
          dsimp only [a₀]; push_cast; rfl
        push_cast at hG_modp
        rw [← ha_cast, hA_eq, hB_eq, hC_eq] at hG_modp
        linear_combination -hG_modp
      have ha0 : (a₀ : ZMod p) = 0 := sq_eq_zero_iff.mp ha_sq
      rw [ha0] at hA_eq hB_eq hC_eq
      simp only [mul_zero, zero_mul] at hA_eq hB_eq hC_eq
      have hn0 : (n : ZMod p) = 0 := by
        have ha_cast : (a₀ : ZMod p) = (A₀ : ZMod p) * (s : ZMod p) ^ 2 +
            2 * (B₀ : ZMod p) * (s : ZMod p) * (t : ZMod p) +
            (C₀ : ZMod p) * (t : ZMod p) ^ 2 - (n : ZMod p) := by
          dsimp only [a₀]; push_cast; rfl
        rw [ha0, hA_eq, hB_eq, hC_eq] at ha_cast
        linear_combination ha_cast
      apply hy.2
      refine ⟨(ZMod.natCast_eq_zero_iff _ p).mp (by simpa [A₀] using hA_eq),
              (ZMod.natCast_eq_zero_iff _ p).mp (by simpa [B₀] using hB_eq),
              (ZMod.natCast_eq_zero_iff _ p).mp (by simpa [C₀] using hC_eq),
              (ZMod.intCast_zmod_eq_zero_iff_dvd n p).mp hn0⟩
    let L := Finset.univ.filter fun h : ZMod p × ZMod p × ZMod p =>
      (g₁ : ZMod p) * h.1 + (g₂ : ZMod p) * h.2.1 + (g₃ : ZMod p) * h.2.2 = -(r : ZMod p)
    have hcardL : L.card ≤ p ^ 2 := card_linear_eq_le_sq _ _ _ _ hgrad_ne
    refine le_trans (Finset.card_le_card_of_injOn
      (fun x => (((x.1.val / p ^ j : ℕ) : ZMod p),
                 ((x.2.1.val / p ^ j : ℕ) : ZMod p),
                 ((x.2.2.val / p ^ j : ℕ) : ZMod p)))
      (fun x hx => ?_) (fun x₁ hx₁ x₂ hx₂ heq => ?_)) hcardL
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, L] at hx ⊢
      obtain ⟨hx_sol, hx_π⟩ := hx
      have hA := zmod_pow_val_decomp x.1 y.1 (congrArg Prod.fst hx_π)
      have hB := zmod_pow_val_decomp x.2.1 y.2.1 (congrArg (fun z => z.2.1) hx_π)
      have hC := zmod_pow_val_decomp x.2.2 y.2.2 (congrArg (fun z => z.2.2) hx_π)
      have hx_dvd : ((p ^ (j + 1) : ℕ) : ℤ) ∣ oddG s t n x.1.val x.2.1.val x.2.2.val := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simp only [oddSol, Finset.mem_filter, Finset.mem_univ, true_and] at hx_sol
        dsimp only [oddG]
        push_cast
        simp only [ZMod.natCast_zmod_val]
        exact sub_eq_zero.mpr hx_sol.1
      rw [hA, hB, hC, oddG_shift] at hx_dvd
      have hsq_dvd : ((p ^ (j + 1) : ℕ) : ℤ) ∣ (((p ^ j : ℕ) : ℤ) ^ 2 *
          (((x.1.val / p ^ j : ℕ) : ℤ) * ((x.2.2.val / p ^ j : ℕ) : ℤ) -
            ((x.2.1.val / p ^ j : ℕ) : ℤ) ^ 2 -
            (((x.1.val / p ^ j : ℕ) : ℤ) * s ^ 2 +
              2 * ((x.2.1.val / p ^ j : ℕ) : ℤ) * s * t +
              ((x.2.2.val / p ^ j : ℕ) : ℤ) * t ^ 2) ^ 2)) := by
        apply dvd_mul_of_dvd_left
        have hpow : p ^ (j + 1) ∣ (p ^ j) ^ 2 := by
          rw [← pow_mul]
          exact pow_dvd_pow p (by omega)
        exact_mod_cast hpow
      have hlin_dvd : ((p ^ (j + 1) : ℕ) : ℤ) ∣
          (oddG s t n A₀ B₀ C₀ + ((p ^ j : ℕ) : ℤ) *
            (g₁ * ((x.1.val / p ^ j : ℕ) : ℤ) + g₂ * ((x.2.1.val / p ^ j : ℕ) : ℤ) +
              g₃ * ((x.2.2.val / p ^ j : ℕ) : ℤ))) :=
        (dvd_add_left hsq_dvd).mp hx_dvd
      rw [hr] at hlin_dvd
      have hfac : ((p ^ j : ℕ) : ℤ) * r + ((p ^ j : ℕ) : ℤ) *
          (g₁ * ((x.1.val / p ^ j : ℕ) : ℤ) + g₂ * ((x.2.1.val / p ^ j : ℕ) : ℤ) +
            g₃ * ((x.2.2.val / p ^ j : ℕ) : ℤ)) =
          ((p ^ j : ℕ) : ℤ) * (r + g₁ * ((x.1.val / p ^ j : ℕ) : ℤ) +
            g₂ * ((x.2.1.val / p ^ j : ℕ) : ℤ) + g₃ * ((x.2.2.val / p ^ j : ℕ) : ℤ)) := by ring
      rw [hfac, show ((p ^ (j + 1) : ℕ) : ℤ) = ((p ^ j : ℕ) : ℤ) * (p : ℤ) by
        rw [pow_succ]; push_cast; ring] at hlin_dvd
      have hp_dvd : (p : ℤ) ∣ (r + g₁ * ((x.1.val / p ^ j : ℕ) : ℤ) +
          g₂ * ((x.2.1.val / p ^ j : ℕ) : ℤ) + g₃ * ((x.2.2.val / p ^ j : ℕ) : ℤ)) :=
        (mul_dvd_mul_iff_left (by exact_mod_cast (pow_ne_zero j hp.ne_zero))).mp hlin_dvd
      have hmodp := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hp_dvd
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast] at hmodp
      linear_combination hmodp
    · dsimp only at heq
      simp only [Finset.mem_coe, Finset.mem_filter] at hx₁ hx₂
      exact Prod.ext
        (zmod_pow_eq_of_cast_and_div _ _ y.1 (congrArg Prod.fst hx₁.2) (congrArg Prod.fst hx₂.2)
          (congrArg Prod.fst heq))
        (Prod.ext
          (zmod_pow_eq_of_cast_and_div _ _ y.2.1 (congrArg (fun z => z.2.1) hx₁.2)
            (congrArg (fun z => z.2.1) hx₂.2) (congrArg (fun z => z.2.1) heq))
          (zmod_pow_eq_of_cast_and_div _ _ y.2.2 (congrArg (fun z => z.2.2) hx₁.2)
            (congrArg (fun z => z.2.2) hx₂.2) (congrArg (fun z => z.2.2) heq)))
  calc (oddSol s t n p (j + 1)).card
      = ∑ y ∈ oddSol s t n p j,
          ((oddSol s t n p (j + 1)).filter fun x => π x = y).card :=
        Finset.card_eq_sum_card_fiberwise hmaps
    _ ≤ ∑ _y ∈ oddSol s t n p j, p ^ 2 := Finset.sum_le_sum hfiber
    _ = (oddSol s t n p j).card * p ^ 2 := by simp
    _ = p ^ 2 * (oddSol s t n p j).card := mul_comm _ _

private theorem card_oddSol_le (s t n : ℤ) {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ∀ k : ℕ, 1 ≤ k →
      (oddSol s t n p k).card ≤ (p ^ 2 + p) * p ^ (2 * (k - 1)) := by
  intro k hk
  have hp : p.Prime := Fact.out
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  induction m with
  | zero =>
    simp only [Nat.zero_add, Nat.sub_self, mul_zero, pow_zero, mul_one]
    have hsub : oddSol s t n p 1 ⊆
        Finset.univ.filter (fun x : ZMod (p ^ 1) × ZMod (p ^ 1) × ZMod (p ^ 1) =>
          x.1 * x.2.2 - x.2.1 ^ 2 =
            (x.1 * (s : ZMod (p ^ 1)) ^ 2 + 2 * x.2.1 * (s : ZMod (p ^ 1)) * (t : ZMod (p ^ 1)) +
              x.2.2 * (t : ZMod (p ^ 1)) ^ 2 - (n : ZMod (p ^ 1))) ^ 2) := by
      intro x hx
      simp only [oddSol, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hx.1
    refine le_trans (Finset.card_le_card hsub) ?_
    have heq : p ^ 1 = p := pow_one p
    refine le_trans (Finset.card_le_card_of_injOn
      (fun x : ZMod (p ^ 1) × ZMod (p ^ 1) × ZMod (p ^ 1) =>
        (ZMod.castHom (dvd_of_eq heq.symm) (ZMod p) x.1,
         ZMod.castHom (dvd_of_eq heq.symm) (ZMod p) x.2.1,
         ZMod.castHom (dvd_of_eq heq.symm) (ZMod p) x.2.2))
      (fun x hx => ?_) (fun x₁ _ x₂ _ h => ?_))
      (card_odd_base_le (p := p) (s : ZMod p) (t : ZMod p) (n : ZMod p))
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have hmap := congrArg (ZMod.castHom (dvd_of_eq heq.symm) (ZMod p)) hx
      simpa only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_intCast] using hmap
    · dsimp only at h
      have hcast : ∀ a b : ZMod (p ^ 1),
          ZMod.castHom (dvd_of_eq heq.symm) (ZMod p) a =
            ZMod.castHom (dvd_of_eq heq.symm) (ZMod p) b → a = b := by
        intro a b hab
        have hsub0 : ZMod.castHom (dvd_of_eq heq.symm) (ZMod p) (a - b) = 0 := by
          rw [map_sub, hab, sub_self]
        have hdvd : p ∣ (a - b).val := by
          rw [← ZMod.natCast_eq_zero_iff]
          have := hsub0
          rw [← ZMod.natCast_zmod_val (a - b), map_natCast] at this
          exact this
        have hdvd' : p ^ 1 ∣ (a - b).val := by simpa only [pow_one] using hdvd
        have h0 : a - b = 0 := by
          rw [← ZMod.natCast_zmod_val (a - b), ZMod.natCast_eq_zero_iff]; exact hdvd'
        exact sub_eq_zero.mp h0
      exact Prod.ext (hcast _ _ (congrArg Prod.fst h))
        (Prod.ext (hcast _ _ (congrArg (fun z => z.2.1) h))
          (hcast _ _ (congrArg (fun z => z.2.2) h)))
  | succ m ih =>
    let j := m + 1
    have hj1 : 1 ≤ j := Nat.succ_pos m
    have hstep := card_oddSol_step s t n (p := p) hp2 j hj1
    have hpow_eq : 2 * (j + 1 - 1) = 2 * (j - 1) + 2 := by omega
    calc (oddSol s t n p (j + 1)).card
        ≤ p ^ 2 * (oddSol s t n p j).card := hstep
      _ ≤ p ^ 2 * ((p ^ 2 + p) * p ^ (2 * (j - 1))) := Nat.mul_le_mul_left _ (ih hj1)
      _ = (p ^ 2 + p) * p ^ (2 * (j + 1 - 1)) := by rw [hpow_eq, pow_add]; ring

private theorem card_orbitSlice_odd_prime_pow_le (v : Fin 4 → ℤ) (hF : descartesForm v = 0)
    (hprim : IsPrimitiveQuadruple v) (x y n : ℤ) {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : 1 ≤ k) :
    (orbitSlice v (wVec x y) n (p ^ k) (Nat.one_le_pow k p hp.pos)).card ≤
      (p ^ 2 + p) * p ^ (2 * (k - 1)) := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have h2cop : Nat.Coprime 2 (p ^ k) := by
    apply Nat.Coprime.pow_right
    exact (Nat.prime_two.coprime_iff_not_dvd).mpr fun h2p =>
      hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2p).symm
  have h2mul : (2 : ZMod (p ^ k)) * (2 : ZMod (p ^ k))⁻¹ = 1 :=
    ZMod.coe_mul_inv_eq_one 2 h2cop
  have h4mul : (4 : ZMod (p ^ k)) * ((2 : ZMod (p ^ k))⁻¹ ^ 2) = 1 := by
    have : (4 : ZMod (p ^ k)) * ((2 : ZMod (p ^ k))⁻¹ ^ 2) =
        ((2 : ZMod (p ^ k)) * (2 : ZMod (p ^ k))⁻¹) ^ 2 := by ring
    rw [this, h2mul, one_pow]
  let φ : (Fin 4 → ZMod (p ^ k)) → ZMod (p ^ k) × ZMod (p ^ k) × ZMod (p ^ k) :=
    fun z => (z 0 + z 1, (2 : ZMod (p ^ k))⁻¹ * (z 0 + z 1 - z 2 + z 3), z 0 + z 3)
  refine le_trans (Finset.card_le_card_of_injOn φ (fun z hz => ?_) (fun z₁ hz₁ z₂ hz₂ heq => ?_))
    (card_oddSol_le (2 * x) y n (p := p) hp2 k hk)
  · simp only [orbitSlice, oddSol, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
      true_and] at hz ⊢
    obtain ⟨γ, rfl⟩ := (mem_orbitModFinset_iff v (p ^ k) _ z).mp hz.1
    have hA : (φ (orbitMap v (p ^ k) γ)).1 = (AGamma v γ : ZMod (p ^ k)) := by
      dsimp only [φ, AGamma, aGamma, bGamma]
      rw [nc_orbitMap_apply_eq_cast, nc_orbitMap_apply_eq_cast, Int.cast_add]
    have hC : (φ (orbitMap v (p ^ k) γ)).2.2 = (CGamma v γ : ZMod (p ^ k)) := by
      dsimp only [φ, CGamma, aGamma, dGamma]
      rw [nc_orbitMap_apply_eq_cast, nc_orbitMap_apply_eq_cast, Int.cast_add]
    have hB : (φ (orbitMap v (p ^ k) γ)).2.1 = (BGamma v γ : ZMod (p ^ k)) := by
      dsimp only [φ]
      have h2B := two_mul_BGamma hF γ
      have h2B_cast : (2 : ZMod (p ^ k)) * (BGamma v γ : ZMod (p ^ k)) =
          orbitMap v (p ^ k) γ 0 + orbitMap v (p ^ k) γ 1 -
            orbitMap v (p ^ k) γ 2 + orbitMap v (p ^ k) γ 3 := by
        simp only [nc_orbitMap_apply_eq_cast]
        have := congrArg (Int.cast : ℤ → ZMod (p ^ k)) h2B
        simpa [aGamma, bGamma, cGamma, dGamma] using this
      rw [← h2B_cast, ← mul_assoc, mul_comm ((2 : ZMod (p ^ k))⁻¹), h2mul, one_mul]
    have ha_eq : (aGamma v γ : ZMod (p ^ k)) =
        (φ (orbitMap v (p ^ k) γ)).1 * ((2 * x : ℤ) : ZMod (p ^ k)) ^ 2 +
          2 * (φ (orbitMap v (p ^ k) γ)).2.1 * ((2 * x : ℤ) : ZMod (p ^ k)) * (y : ZMod (p ^ k)) +
          (φ (orbitMap v (p ^ k) γ)).2.2 * (y : ZMod (p ^ k)) ^ 2 - (n : ZMod (p ^ k)) := by
      rw [hA, hB, hC]
      have hinner : ((stdInner (wVec x y) (vGamma v γ) - n : ℤ) : ZMod (p ^ k)) = 0 := by
        rw [← nc_inner_orbitMap_eq_cast, hz.2, sub_self]
      rw [stdInner_wVec_eq_frakFGamma hF γ x y] at hinner
      unfold frakFGamma fGamma at hinner
      push_cast at hinner ⊢
      linear_combination -hinner
    constructor
    · rw [← ha_eq, hA, hB, hC]
      have hdisc := congrArg (Int.cast : ℤ → ZMod (p ^ k)) (discriminant_fGamma hF γ)
      push_cast at hdisc
      have hmul := congrArg (fun w => ((2 : ZMod (p ^ k))⁻¹ ^ 2) * w) hdisc
      have hsimp : (4 : ZMod (p ^ k)) * ((2 : ZMod (p ^ k))⁻¹ ^ 2) = 1 := h4mul
      linear_combination ((BGamma v γ : ZMod (p ^ k)) ^ 2 -
        (AGamma v γ : ZMod (p ^ k)) * (CGamma v γ : ZMod (p ^ k)) +
        (aGamma v γ : ZMod (p ^ k)) ^ 2) * hsimp - hmul
    · rintro ⟨hdA, hdB, hdC, hdn⟩
      have hprim_u := isPrimitive_vGamma hprim γ
      have hdvd_p : ∀ c : ℤ, p ∣ (c : ZMod (p ^ k)).val → (p : ℤ) ∣ c := by
        intro c hc
        have hp_dvd : p ∣ p ^ k := dvd_pow_self p (by omega)
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        have h1 : ((c : ZMod (p ^ k)).val : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hc
        have h2 : ZMod.castHom hp_dvd (ZMod p) (c : ZMod (p ^ k)) = (c : ZMod p) := map_intCast _ _
        rw [← h2, ← ZMod.natCast_zmod_val (c : ZMod (p ^ k)), map_natCast]
        exact h1
      rw [hA] at hdA; rw [hB] at hdB; rw [hC] at hdC
      have hpA : (p : ℤ) ∣ AGamma v γ := hdvd_p _ hdA
      have hpB : (p : ℤ) ∣ BGamma v γ := hdvd_p _ hdB
      have hpC : (p : ℤ) ∣ CGamma v γ := hdvd_p _ hdC
      have hpa : (p : ℤ) ∣ aGamma v γ := by
        have hinner : ((p ^ k : ℕ) : ℤ) ∣ (stdInner (wVec x y) (vGamma v γ) - n) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← nc_inner_orbitMap_eq_cast, hz.2, sub_self]
        have hp_in : (p : ℤ) ∣ (stdInner (wVec x y) (vGamma v γ) - n) :=
          dvd_trans (Int.ofNat_dvd.mpr (dvd_pow_self p (by omega))) hinner
        rw [stdInner_wVec_eq_frakFGamma hF γ x y] at hp_in
        unfold frakFGamma fGamma at hp_in
        have hcomb : (p : ℤ) ∣ (AGamma v γ * (2 * x) ^ 2 + 2 * BGamma v γ * (2 * x) * y +
            CGamma v γ * y ^ 2 - n) :=
          dvd_sub (dvd_add (dvd_add (dvd_mul_of_dvd_left hpA _)
            (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpB _) _) _))
            (dvd_mul_of_dvd_left hpC _)) hdn
        have heq_a : aGamma v γ =
            (AGamma v γ * (2 * x) ^ 2 + 2 * BGamma v γ * (2 * x) * y + CGamma v γ * y ^ 2 - n) -
            (AGamma v γ * (2 * x) ^ 2 + 2 * BGamma v γ * (2 * x) * y + CGamma v γ * y ^ 2 -
              aGamma v γ - n) := by ring
        rw [heq_a]
        exact dvd_sub hcomb hp_in
      have hdiv_all : ∀ i : Fin 4, (p : ℤ) ∣ vGamma v γ i := by
        intro i
        have h2B := two_mul_BGamma hF γ
        fin_cases i
        · exact hpa
        · change (p : ℤ) ∣ vGamma v γ 1
          have : vGamma v γ 1 = AGamma v γ - aGamma v γ := by unfold AGamma aGamma bGamma; ring
          rw [this]; exact dvd_sub hpA hpa
        · change (p : ℤ) ∣ vGamma v γ 2
          have : vGamma v γ 2 = AGamma v γ + CGamma v γ - aGamma v γ - 2 * BGamma v γ := by
            unfold AGamma CGamma aGamma bGamma cGamma dGamma at *; linarith
          rw [this]; exact dvd_sub (dvd_sub (dvd_add hpA hpC) hpa) (dvd_mul_of_dvd_right hpB 2)
        · change (p : ℤ) ∣ vGamma v γ 3
          have : vGamma v γ 3 = CGamma v γ - aGamma v γ := by unfold CGamma aGamma dGamma; ring
          rw [this]; exact dvd_sub hpC hpa
      have hp1 : p = 1 := hprim_u p hdiv_all
      exact hp.ne_one hp1
  · simp only [orbitSlice, Finset.mem_coe, Finset.mem_filter] at hz₁ hz₂
    obtain ⟨γ₁, rfl⟩ := (mem_orbitModFinset_iff v (p ^ k) _ z₁).mp hz₁.1
    obtain ⟨γ₂, rfl⟩ := (mem_orbitModFinset_iff v (p ^ k) _ z₂).mp hz₂.1
    have hA_eq : orbitMap v (p ^ k) γ₁ 0 + orbitMap v (p ^ k) γ₁ 1 =
        orbitMap v (p ^ k) γ₂ 0 + orbitMap v (p ^ k) γ₂ 1 := congrArg Prod.fst heq
    have hB_eq : (2 : ZMod (p ^ k))⁻¹ * (orbitMap v (p ^ k) γ₁ 0 + orbitMap v (p ^ k) γ₁ 1 -
          orbitMap v (p ^ k) γ₁ 2 + orbitMap v (p ^ k) γ₁ 3) =
        (2 : ZMod (p ^ k))⁻¹ * (orbitMap v (p ^ k) γ₂ 0 + orbitMap v (p ^ k) γ₂ 1 -
          orbitMap v (p ^ k) γ₂ 2 + orbitMap v (p ^ k) γ₂ 3) := congrArg (fun w => w.2.1) heq
    have hC_eq : orbitMap v (p ^ k) γ₁ 0 + orbitMap v (p ^ k) γ₁ 3 =
        orbitMap v (p ^ k) γ₂ 0 + orbitMap v (p ^ k) γ₂ 3 := congrArg (fun w => w.2.2) heq
    have h2B_eq : orbitMap v (p ^ k) γ₁ 0 + orbitMap v (p ^ k) γ₁ 1 -
          orbitMap v (p ^ k) γ₁ 2 + orbitMap v (p ^ k) γ₁ 3 =
        orbitMap v (p ^ k) γ₂ 0 + orbitMap v (p ^ k) γ₂ 1 -
          orbitMap v (p ^ k) γ₂ 2 + orbitMap v (p ^ k) γ₂ 3 := by
      have hm := congrArg (fun w => (2 : ZMod (p ^ k)) * w) hB_eq
      simp only [← mul_assoc, h2mul, one_mul] at hm
      exact hm
    have hz0_formula : ∀ (γ : Gamma),
        (∑ i : Fin 4, (wVec x y i : ZMod (p ^ k)) * orbitMap v (p ^ k) γ i = (n : ZMod (p ^ k))) →
        orbitMap v (p ^ k) γ 0 =
          (φ (orbitMap v (p ^ k) γ)).1 * ((2 * x : ℤ) : ZMod (p ^ k)) ^ 2 +
            2 * (φ (orbitMap v (p ^ k) γ)).2.1 * ((2 * x : ℤ) : ZMod (p ^ k)) * (y : ZMod (p ^ k)) +
            (φ (orbitMap v (p ^ k) γ)).2.2 * (y : ZMod (p ^ k)) ^ 2 - (n : ZMod (p ^ k)) := by
      intro γ hγ
      have hA : (φ (orbitMap v (p ^ k) γ)).1 = (AGamma v γ : ZMod (p ^ k)) := by
        dsimp only [φ, AGamma, aGamma, bGamma]
        rw [nc_orbitMap_apply_eq_cast, nc_orbitMap_apply_eq_cast, Int.cast_add]
      have hC : (φ (orbitMap v (p ^ k) γ)).2.2 = (CGamma v γ : ZMod (p ^ k)) := by
        dsimp only [φ, CGamma, aGamma, dGamma]
        rw [nc_orbitMap_apply_eq_cast, nc_orbitMap_apply_eq_cast, Int.cast_add]
      have hB : (φ (orbitMap v (p ^ k) γ)).2.1 = (BGamma v γ : ZMod (p ^ k)) := by
        dsimp only [φ]
        have h2B := congrArg (Int.cast : ℤ → ZMod (p ^ k)) (two_mul_BGamma hF γ)
        have h2B' : (2 : ZMod (p ^ k)) * (BGamma v γ : ZMod (p ^ k)) =
            orbitMap v (p ^ k) γ 0 + orbitMap v (p ^ k) γ 1 -
              orbitMap v (p ^ k) γ 2 + orbitMap v (p ^ k) γ 3 := by
          simp only [nc_orbitMap_apply_eq_cast]
          simpa [aGamma, bGamma, cGamma, dGamma] using h2B
        rw [← h2B', ← mul_assoc, mul_comm ((2 : ZMod (p ^ k))⁻¹), h2mul, one_mul]
      rw [hA, hB, hC, nc_orbitMap_apply_eq_cast]
      have hinner : ((stdInner (wVec x y) (vGamma v γ) - n : ℤ) : ZMod (p ^ k)) = 0 := by
        rw [← nc_inner_orbitMap_eq_cast, hγ, sub_self]
      rw [stdInner_wVec_eq_frakFGamma hF γ x y] at hinner
      unfold frakFGamma fGamma aGamma at hinner
      push_cast at hinner ⊢
      linear_combination -hinner
    have hz0 : orbitMap v (p ^ k) γ₁ 0 = orbitMap v (p ^ k) γ₂ 0 := by
      rw [hz0_formula γ₁ hz₁.2, hz0_formula γ₂ hz₂.2, heq]
    funext i
    fin_cases i
    · exact hz0
    · change orbitMap v (p ^ k) γ₁ 1 = orbitMap v (p ^ k) γ₂ 1
      linear_combination hA_eq - hz0
    · change orbitMap v (p ^ k) γ₁ 2 = orbitMap v (p ^ k) γ₂ 2
      linear_combination hA_eq + hC_eq - hz0 - h2B_eq
    · change orbitMap v (p ^ k) γ₁ 3 = orbitMap v (p ^ k) γ₂ 3
      linear_combination hC_eq - hz0

private theorem descartesForm_shift_evenSum (u₀ u₁ u₂ u₃ m h₀ h₁ h₂ h₃ M : ℤ)
    (hsum : u₀ + u₁ + u₂ + u₃ = 2 * m) :
    descartesForm ![u₀ + M * h₀, u₁ + M * h₁, u₂ + M * h₂, u₃ + M * h₃] =
      descartesForm ![u₀, u₁, u₂, u₃] +
        4 * M * ((u₀ - m) * h₀ + (u₁ - m) * h₁ + (u₂ - m) * h₂ + (u₃ - m) * h₃) +
        M ^ 2 * descartesForm ![h₀, h₁, h₂, h₃] := by
  unfold descartesForm
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination (-2 * M * (h₀ + h₁ + h₂ + h₃)) * hsum

private theorem prim_null_even_and_gradOdd {u : Fin 4 → ℤ} (hF : descartesForm u = 0)
    (hprim : IsPrimitiveQuadruple u) :
    (u 0 + u 1 + u 2 + u 3) % 2 = 0 ∧
      let m := (u 0 + u 1 + u 2 + u 3) / 2
      (u 0 - m) % 2 ≠ 0 ∨ (u 1 - m) % 2 ≠ 0 ∨ (u 2 - m) % 2 ≠ 0 := by
  have heven : (u 0 + u 1 + u 2 + u 3) % 2 = 0 := by
    have h := hF
    unfold descartesForm at h
    have hsq : (u 0 + u 1 + u 2 + u 3) ^ 2 = 2 * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) := by
      linarith
    have h2 : (2 : ℤ) ∣ (u 0 + u 1 + u 2 + u 3) ^ 2 := ⟨_, hsq⟩
    have h2' : (2 : ℤ) ∣ (u 0 + u 1 + u 2 + u 3) :=
      Int.prime_two.dvd_of_dvd_pow h2
    omega
  refine ⟨heven, ?_⟩
  dsimp only
  set m := (u 0 + u 1 + u 2 + u 3) / 2
  have h2m : u 0 + u 1 + u 2 + u 3 = 2 * m := by omega
  by_contra h
  push Not at h
  obtain ⟨h0, h1, h2⟩ := h
  have h3 : (u 3 - m) % 2 = 0 := by omega
  by_cases hm : m % 2 = 0
  · have hall : ∀ i : Fin 4, (2 : ℤ) ∣ u i := by
      intro i
      fin_cases i
      · change (2 : ℤ) ∣ u 0; exact ⟨u 0 / 2, by omega⟩
      · change (2 : ℤ) ∣ u 1; exact ⟨u 1 / 2, by omega⟩
      · change (2 : ℤ) ∣ u 2; exact ⟨u 2 / 2, by omega⟩
      · change (2 : ℤ) ∣ u 3; exact ⟨u 3 / 2, by omega⟩
    have h21 : (2 : ℕ) = 1 := hprim 2 hall
    omega
  · obtain ⟨km, hkm⟩ : ∃ k : ℤ, m = 2 * k + 1 := ⟨m / 2, by omega⟩
    obtain ⟨k0, hk0⟩ : ∃ k : ℤ, u 0 = 2 * k + 1 := ⟨u 0 / 2, by omega⟩
    obtain ⟨k1, hk1⟩ : ∃ k : ℤ, u 1 = 2 * k + 1 := ⟨u 1 / 2, by omega⟩
    obtain ⟨k2, hk2⟩ : ∃ k : ℤ, u 2 = 2 * k + 1 := ⟨u 2 / 2, by omega⟩
    obtain ⟨k3, hk3⟩ : ∃ k : ℤ, u 3 = 2 * k + 1 := ⟨u 3 / 2, by omega⟩
    have hmod8 : descartesForm u =
        8 * (k0 ^ 2 + k0 + k1 ^ 2 + k1 + k2 ^ 2 + k2 + k3 ^ 2 + k3 -
             2 * km ^ 2 - 2 * km) + 4 := by
      unfold descartesForm
      rw [h2m, hkm, hk0, hk1, hk2, hk3]
      ring
    rw [hF] at hmod8
    omega

private def twoPowY3 (w : Fin 4 → ℤ) (n uInv a b c : ℤ) : ℤ :=
  uInv * (n - w 0 * a - w 1 * b - w 2 * c)

private def twoPowG2 (w : Fin 4 → ℤ) (n uInv a b c : ℤ) : ℤ :=
  descartesForm ![a, b, c, twoPowY3 w n uInv a b c]

private def twoPowEvenS (w : Fin 4 → ℤ) (n uInv a b c : ℤ) : Prop :=
  (a + b + c + twoPowY3 w n uInv a b c) % 2 = 0

private def twoPowGradO (w : Fin 4 → ℤ) (n uInv a b c : ℤ) : Prop :=
  let m := (a + b + c + twoPowY3 w n uInv a b c) / 2
  (a - m) % 2 ≠ 0 ∨ (b - m) % 2 ≠ 0 ∨ (c - m) % 2 ≠ 0

private theorem twoPowG2_shift (w : Fin 4 → ℤ) (n uInv : ℤ) (r : ℕ) (a b c h₀ h₁ h₂ : ℤ)
    (hev : twoPowEvenS w n uInv a b c) :
    let m := (a + b + c + twoPowY3 w n uInv a b c) / 2
    let δ₃ := -uInv * (w 0 * h₀ + w 1 * h₁ + w 2 * h₂)
    twoPowG2 w n uInv (a + ((2 ^ r : ℕ) : ℤ) * h₀) (b + ((2 ^ r : ℕ) : ℤ) * h₁)
        (c + ((2 ^ r : ℕ) : ℤ) * h₂) =
      twoPowG2 w n uInv a b c +
        4 * ((2 ^ r : ℕ) : ℤ) * ((a - m) * h₀ + (b - m) * h₁ + (c - m) * h₂ +
          (twoPowY3 w n uInv a b c - m) * δ₃) +
        ((2 ^ r : ℕ) : ℤ) ^ 2 * descartesForm ![h₀, h₁, h₂, δ₃] := by
  have hy3_eq : twoPowY3 w n uInv (a + ((2 ^ r : ℕ) : ℤ) * h₀) (b + ((2 ^ r : ℕ) : ℤ) * h₁)
      (c + ((2 ^ r : ℕ) : ℤ) * h₂) =
      twoPowY3 w n uInv a b c + ((2 ^ r : ℕ) : ℤ) * (-uInv * (w 0 * h₀ + w 1 * h₁ + w 2 * h₂)) := by
    dsimp only [twoPowY3]; ring
  dsimp only [twoPowG2]
  rw [hy3_eq]
  exact descartesForm_shift_evenSum a b c (twoPowY3 w n uInv a b c) _ h₀ h₁ h₂ _ ((2 ^ r : ℕ) : ℤ)
    (by dsimp only [twoPowEvenS] at hev; omega)

private theorem twoPow_inv_mod (w : Fin 4 → ℤ) (n uInv : ℤ) {r : ℕ} (hr : 2 ≤ r)
    {a b c a' b' c' : ℤ}
    (ha : ((2 ^ r : ℕ) : ℤ) ∣ (a' - a)) (hb : ((2 ^ r : ℕ) : ℤ) ∣ (b' - b))
    (hc : ((2 ^ r : ℕ) : ℤ) ∣ (c' - c)) :
    (twoPowEvenS w n uInv a b c ↔ twoPowEvenS w n uInv a' b' c') ∧
    (twoPowEvenS w n uInv a b c → (twoPowGradO w n uInv a b c ↔ twoPowGradO w n uInv a' b' c')) ∧
    (twoPowEvenS w n uInv a b c →
      (((2 ^ (r + 2) : ℕ) : ℤ) ∣ twoPowG2 w n uInv a b c ↔
       ((2 ^ (r + 2) : ℕ) : ℤ) ∣ twoPowG2 w n uInv a' b' c')) := by
  rcases ha with ⟨h₀, ha⟩; rcases hb with ⟨h₁, hb⟩; rcases hc with ⟨h₂, hc⟩
  have ha' : a' = a + ((2 ^ r : ℕ) : ℤ) * h₀ := by linarith
  have hb' : b' = b + ((2 ^ r : ℕ) : ℤ) * h₁ := by linarith
  have hc' : c' = c + ((2 ^ r : ℕ) : ℤ) * h₂ := by linarith
  have h4_dvd : (4 : ℤ) ∣ ((2 ^ r : ℕ) : ℤ) := by
    have : 2 ^ 2 ∣ 2 ^ r := pow_dvd_pow 2 hr
    exact_mod_cast this
  obtain ⟨da, hda⟩ : (4 : ℤ) ∣ (a' - a) := dvd_trans h4_dvd ⟨h₀, ha⟩
  obtain ⟨db, hdb⟩ : (4 : ℤ) ∣ (b' - b) := dvd_trans h4_dvd ⟨h₁, hb⟩
  obtain ⟨dc, hdc⟩ : (4 : ℤ) ∣ (c' - c) := dvd_trans h4_dvd ⟨h₂, hc⟩
  have hy3_eq : twoPowY3 w n uInv a' b' c' =
      twoPowY3 w n uInv a b c + ((2 ^ r : ℕ) : ℤ) * (-uInv * (w 0 * h₀ + w 1 * h₁ + w 2 * h₂)) := by
    rw [ha', hb', hc']; dsimp only [twoPowY3]; ring
  obtain ⟨dy, hdy⟩ : (4 : ℤ) ∣ (twoPowY3 w n uInv a' b' c' - twoPowY3 w n uInv a b c) :=
    dvd_trans h4_dvd ⟨-uInv * (w 0 * h₀ + w 1 * h₁ + w 2 * h₂), by linarith⟩
  have ha4 : a' = a + 4 * da := by linarith
  have hb4 : b' = b + 4 * db := by linarith
  have hc4 : c' = c + 4 * dc := by linarith
  have hy4 : twoPowY3 w n uInv a' b' c' = twoPowY3 w n uInv a b c + 4 * dy := by linarith
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [twoPowEvenS]; rw [hy4, ha4, hb4, hc4]; omega
  · intro hev; dsimp only [twoPowGradO]; rw [hy4, ha4, hb4, hc4]; omega
  · intro hev
    rw [ha', hb', hc', twoPowG2_shift w n uInv r a b c h₀ h₁ h₂ hev]
    have h1 : ((2 ^ (r + 2) : ℕ) : ℤ) ∣
        (4 * ((2 ^ r : ℕ) : ℤ) * ((a - (a + b + c + twoPowY3 w n uInv a b c) / 2) * h₀ +
          (b - (a + b + c + twoPowY3 w n uInv a b c) / 2) * h₁ +
          (c - (a + b + c + twoPowY3 w n uInv a b c) / 2) * h₂ +
          (twoPowY3 w n uInv a b c - (a + b + c + twoPowY3 w n uInv a b c) / 2) *
            (-uInv * (w 0 * h₀ + w 1 * h₁ + w 2 * h₂)))) := by
      rw [show (4 : ℤ) * ((2 ^ r : ℕ) : ℤ) = ((2 ^ (r + 2) : ℕ) : ℤ) by
        rw [pow_add]; push_cast; ring]
      exact dvd_mul_right _ _
    have h2 : ((2 ^ (r + 2) : ℕ) : ℤ) ∣
        (((2 ^ r : ℕ) : ℤ) ^ 2 * descartesForm ![h₀, h₁, h₂, -uInv * (w 0 * h₀ + w 1 * h₁ + w 2 * h₂)]) := by
      apply dvd_mul_of_dvd_left
      have hpow : 2 ^ (r + 2) ∣ (2 ^ r) ^ 2 := by
        rw [← pow_mul]; exact pow_dvd_pow 2 (by omega)
      exact_mod_cast hpow
    have hadd := dvd_add h1 h2
    rw [add_assoc]
    exact ⟨fun hG => dvd_add hG hadd, fun hG => (dvd_add_left hadd).mp hG⟩

private noncomputable def twoPowEvenSol (w : Fin 4 → ℤ) (n uInv : ℤ) (r : ℕ) :
    Finset (ZMod (2 ^ r) × ZMod (2 ^ r) × ZMod (2 ^ r)) := by
  classical
  letI : NeZero (2 ^ r) := ⟨pow_ne_zero r (by decide)⟩
  exact Finset.univ.filter fun x =>
    ((2 ^ (r + 2) : ℕ) : ℤ) ∣ twoPowG2 w n uInv x.1.val x.2.1.val x.2.2.val ∧
    twoPowEvenS w n uInv x.1.val x.2.1.val x.2.2.val ∧
    twoPowGradO w n uInv x.1.val x.2.1.val x.2.2.val

private theorem card_twoPowEvenSol_step (w : Fin 4 → ℤ)
    (hw0 : w 0 % 2 = 0) (hw1 : w 1 % 2 = 0) (hw2 : w 2 % 2 = 0)
    (n uInv : ℤ) {r : ℕ} (hr : 3 ≤ r) :
    (twoPowEvenSol w n uInv (r + 1)).card ≤ 4 * (twoPowEvenSol w n uInv r).card := by
  classical
  have hdvd_pow : 2 ^ r ∣ 2 ^ (r + 1) := pow_dvd_pow 2 (Nat.le_succ r)
  have : NeZero (2 ^ r) := ⟨pow_ne_zero r (by decide)⟩
  have : NeZero (2 ^ (r + 1)) := ⟨pow_ne_zero (r + 1) (by decide)⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let π : ZMod (2 ^ (r + 1)) × ZMod (2 ^ (r + 1)) × ZMod (2 ^ (r + 1)) →
      ZMod (2 ^ r) × ZMod (2 ^ r) × ZMod (2 ^ r) :=
    fun x => (ZMod.castHom hdvd_pow (ZMod (2 ^ r)) x.1,
              ZMod.castHom hdvd_pow (ZMod (2 ^ r)) x.2.1,
              ZMod.castHom hdvd_pow (ZMod (2 ^ r)) x.2.2)
  have hmaps : ∀ x ∈ twoPowEvenSol w n uInv (r + 1), π x ∈ twoPowEvenSol w n uInv r := by
    intro x hx
    simp only [twoPowEvenSol, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    have hA := zmod_pow_val_decomp (p := 2) x.1 (π x).1 rfl
    have hB := zmod_pow_val_decomp (p := 2) x.2.1 (π x).2.1 rfl
    have hC := zmod_pow_val_decomp (p := 2) x.2.2 (π x).2.2 rfl
    have hinv := twoPow_inv_mod w n uInv (r := r) (by omega)
      ⟨((x.1.val / 2 ^ r : ℕ) : ℤ), sub_eq_of_eq_add' hA⟩
      ⟨((x.2.1.val / 2 ^ r : ℕ) : ℤ), sub_eq_of_eq_add' hB⟩
      ⟨((x.2.2.val / 2 ^ r : ℕ) : ℤ), sub_eq_of_eq_add' hC⟩
    have hev_π : twoPowEvenS w n uInv (π x).1.val (π x).2.1.val (π x).2.2.val := hinv.1.mpr hx.2.1
    have hG_r : ((2 ^ (r + 2) : ℕ) : ℤ) ∣ twoPowG2 w n uInv x.1.val x.2.1.val x.2.2.val :=
      dvd_trans (Int.ofNat_dvd.mpr (pow_dvd_pow 2 (by omega))) hx.1
    exact ⟨(hinv.2.2 hev_π).mpr hG_r, hev_π, (hinv.2.1 hev_π).mpr hx.2.2⟩
  have hfiber : ∀ y ∈ twoPowEvenSol w n uInv r,
      ((twoPowEvenSol w n uInv (r + 1)).filter fun x => π x = y).card ≤ 4 := by
    intro y hy
    simp only [twoPowEvenSol, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    obtain ⟨⟨q₀, hq₀⟩, hev, hgrad⟩ := hy
    let a : ℤ := y.1.val
    let b : ℤ := y.2.1.val
    let c : ℤ := y.2.2.val
    let m₀ : ℤ := (a + b + c + twoPowY3 w n uInv a b c) / 2
    have hne2 : ((a - m₀ : ℤ) : ZMod 2) ≠ 0 ∨ ((b - m₀ : ℤ) : ZMod 2) ≠ 0 ∨
        ((c - m₀ : ℤ) : ZMod 2) ≠ 0 := by
      have hiff : ∀ z : ℤ, (z : ZMod 2) ≠ 0 ↔ z % 2 ≠ 0 := fun z => by
        rw [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]; omega
      dsimp only [twoPowGradO] at hgrad
      simpa only [hiff] using hgrad
    let L := Finset.univ.filter fun h : ZMod 2 × ZMod 2 × ZMod 2 =>
      ((a - m₀ : ℤ) : ZMod 2) * h.1 + ((b - m₀ : ℤ) : ZMod 2) * h.2.1 +
        ((c - m₀ : ℤ) : ZMod 2) * h.2.2 = -(q₀ : ZMod 2)
    have hcardL : L.card ≤ 4 :=
      le_trans (card_linear_eq_le_sq (p := 2) _ _ _ _ hne2) (by decide)
    refine le_trans (Finset.card_le_card_of_injOn
      (fun x => (((x.1.val / 2 ^ r : ℕ) : ZMod 2),
                 ((x.2.1.val / 2 ^ r : ℕ) : ZMod 2),
                 ((x.2.2.val / 2 ^ r : ℕ) : ZMod 2)))
      (fun x hx => ?_) (fun x₁ hx₁ x₂ hx₂ heq => ?_)) hcardL
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, L] at hx ⊢
      obtain ⟨hx_sol, hx_π⟩ := hx
      simp only [twoPowEvenSol, Finset.mem_filter, Finset.mem_univ, true_and] at hx_sol
      have hA := zmod_pow_val_decomp (p := 2) x.1 y.1 (congrArg Prod.fst hx_π)
      have hB := zmod_pow_val_decomp (p := 2) x.2.1 y.2.1 (congrArg (fun z => z.2.1) hx_π)
      have hC := zmod_pow_val_decomp (p := 2) x.2.2 y.2.2 (congrArg (fun z => z.2.2) hx_π)
      have hx_dvd := hx_sol.1
      rw [hA, hB, hC, twoPowG2_shift w n uInv r a b c _ _ _ hev] at hx_dvd
      have hsq_dvd : ((2 ^ (r + 3) : ℕ) : ℤ) ∣
          (((2 ^ r : ℕ) : ℤ) ^ 2 * descartesForm
            ![((x.1.val / 2 ^ r : ℕ) : ℤ), ((x.2.1.val / 2 ^ r : ℕ) : ℤ),
              ((x.2.2.val / 2 ^ r : ℕ) : ℤ),
              -uInv * (w 0 * ((x.1.val / 2 ^ r : ℕ) : ℤ) +
                w 1 * ((x.2.1.val / 2 ^ r : ℕ) : ℤ) +
                w 2 * ((x.2.2.val / 2 ^ r : ℕ) : ℤ))]) := by
        apply dvd_mul_of_dvd_left
        have hpow : 2 ^ (r + 3) ∣ (2 ^ r) ^ 2 := by
          rw [← pow_mul]; exact pow_dvd_pow 2 (by omega)
        exact_mod_cast hpow
      have hlin_dvd : ((2 ^ (r + 3) : ℕ) : ℤ) ∣
          (twoPowG2 w n uInv a b c + 4 * ((2 ^ r : ℕ) : ℤ) *
            ((a - m₀) * ((x.1.val / 2 ^ r : ℕ) : ℤ) +
              (b - m₀) * ((x.2.1.val / 2 ^ r : ℕ) : ℤ) +
              (c - m₀) * ((x.2.2.val / 2 ^ r : ℕ) : ℤ) +
              (twoPowY3 w n uInv a b c - m₀) * (-uInv * (w 0 * ((x.1.val / 2 ^ r : ℕ) : ℤ) +
                w 1 * ((x.2.1.val / 2 ^ r : ℕ) : ℤ) +
                w 2 * ((x.2.2.val / 2 ^ r : ℕ) : ℤ))))) :=
        (dvd_add_left hsq_dvd).mp hx_dvd
      rw [hq₀, show (4 : ℤ) * ((2 ^ r : ℕ) : ℤ) = ((2 ^ (r + 2) : ℕ) : ℤ) by
        rw [pow_add]; push_cast; ring, ← mul_add,
        show ((2 ^ (r + 3) : ℕ) : ℤ) = ((2 ^ (r + 2) : ℕ) : ℤ) * 2 by
          rw [pow_succ]; push_cast; ring] at hlin_dvd
      have h2dvd := (mul_dvd_mul_iff_left
        (by exact_mod_cast (pow_ne_zero (r + 2) (by decide : 2 ≠ 0)))).mp hlin_dvd
      have hmod2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr h2dvd
      have hw0_z : (w 0 : ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr ⟨w 0 / 2, by omega⟩
      have hw1_z : (w 1 : ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr ⟨w 1 / 2, by omega⟩
      have hw2_z : (w 2 : ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr ⟨w 2 / 2, by omega⟩
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_neg] at hmod2
      rw [hw0_z, hw1_z, hw2_z] at hmod2
      simp only [zero_mul, add_zero, mul_zero] at hmod2
      linear_combination hmod2
    · dsimp only at heq
      simp only [Finset.mem_coe, Finset.mem_filter] at hx₁ hx₂
      exact Prod.ext
        (zmod_pow_eq_of_cast_and_div (p := 2) _ _ y.1 (congrArg Prod.fst hx₁.2)
          (congrArg Prod.fst hx₂.2) (congrArg Prod.fst heq))
        (Prod.ext
          (zmod_pow_eq_of_cast_and_div (p := 2) _ _ y.2.1 (congrArg (fun z => z.2.1) hx₁.2)
            (congrArg (fun z => z.2.1) hx₂.2) (congrArg (fun z => z.2.1) heq))
          (zmod_pow_eq_of_cast_and_div (p := 2) _ _ y.2.2 (congrArg (fun z => z.2.2) hx₁.2)
            (congrArg (fun z => z.2.2) hx₂.2) (congrArg (fun z => z.2.2) heq)))
  calc (twoPowEvenSol w n uInv (r + 1)).card
      = ∑ y ∈ twoPowEvenSol w n uInv r,
          ((twoPowEvenSol w n uInv (r + 1)).filter fun x => π x = y).card :=
        Finset.card_eq_sum_card_fiberwise hmaps
    _ ≤ ∑ _y ∈ twoPowEvenSol w n uInv r, 4 := Finset.sum_le_sum hfiber
    _ = (twoPowEvenSol w n uInv r).card * 4 := by simp
    _ = 4 * (twoPowEvenSol w n uInv r).card := mul_comm _ _

private theorem card_twoPowEvenSol_le (w : Fin 4 → ℤ)
    (hw0 : w 0 % 2 = 0) (hw1 : w 1 % 2 = 0) (hw2 : w 2 % 2 = 0)
    (n uInv : ℤ) (r : ℕ) (hr : 3 ≤ r) :
    (twoPowEvenSol w n uInv r).card ≤ 8 * 4 ^ r := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 3 := ⟨r - 3, by omega⟩
  induction m with
  | zero =>
    calc (twoPowEvenSol w n uInv 3).card
        ≤ (Finset.univ : Finset (ZMod (2 ^ 3) × ZMod (2 ^ 3) × ZMod (2 ^ 3))).card :=
          Finset.card_le_univ _
      _ = 512 := by simp [Fintype.card_prod, ZMod.card]
      _ = 8 * 4 ^ 3 := by decide
  | succ m ih =>
    have hstep := card_twoPowEvenSol_step w hw0 hw1 hw2 n uInv (r := m + 3) (by omega)
    calc (twoPowEvenSol w n uInv (m + 3 + 1)).card
        ≤ 4 * (twoPowEvenSol w n uInv (m + 3)).card := hstep
      _ ≤ 4 * (8 * 4 ^ (m + 3)) := Nat.mul_le_mul_left 4 (ih (by omega))
      _ = 8 * 4 ^ (m + 3 + 1) := by rw [pow_succ]; ring

private noncomputable def twoPowSliceFinset (w : Fin 4 → ℤ) (n : ℤ) (k : ℕ) :
    Finset (Fin 4 → ZMod (2 ^ k)) := by
  classical
  letI : NeZero (2 ^ k) := ⟨pow_ne_zero k (by decide)⟩
  exact Finset.univ.filter fun z =>
    ∃ u : Fin 4 → ℤ, descartesForm u = 0 ∧ IsPrimitiveQuadruple u ∧
      (∀ i : Fin 4, z i = (u i : ZMod (2 ^ k))) ∧
      ((2 ^ k : ℕ) : ℤ) ∣ (stdInner w u - n)

private theorem card_two_pow_odd3_le (w : Fin 4 → ℤ)
    (hw3 : w 3 % 2 = 1) (hw0 : w 0 % 2 = 0) (hw1 : w 1 % 2 = 0) (hw2 : w 2 % 2 = 0)
    (n : ℤ) (k : ℕ) :
    (twoPowSliceFinset w n k).card ≤ 32 * (2 ^ k) ^ 2 := by
  classical
  have : NeZero (2 ^ k) := ⟨pow_ne_zero k (by decide)⟩
  have hw3_cop : Nat.Coprime (w 3).natAbs (2 ^ k) := by
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_two_right]
    have : (w 3).natAbs % 2 = 1 := by omega
    exact Nat.odd_iff.mpr this
  have hw3_unit : IsUnit (w 3 : ZMod (2 ^ k)) := by
    rw [← ZMod.isUnit_iff_coprime] at hw3_cop
    rcases Int.natAbs_eq (w 3) with h | h
    · have hc : (w 3 : ZMod (2 ^ k)) = ((w 3).natAbs : ZMod (2 ^ k)) := by
        rw [← Int.cast_natCast, ← h]
      rwa [hc]
    · have hc : (w 3 : ZMod (2 ^ k)) = -((w 3).natAbs : ZMod (2 ^ k)) := by
        rw [← Int.cast_natCast, ← Int.cast_neg, ← h]
      rw [hc]
      exact hw3_cop.neg
  obtain ⟨uUnit, huUnit⟩ := hw3_unit
  have hz3_uniq : ∀ z₁ ∈ twoPowSliceFinset w n k, ∀ z₂ ∈ twoPowSliceFinset w n k,
      z₁ 0 = z₂ 0 → z₁ 1 = z₂ 1 → z₁ 2 = z₂ 2 → z₁ = z₂ := by
    intro z₁ hz₁ z₂ hz₂ h0 h1 h2
    have hlin : ∀ z ∈ twoPowSliceFinset w n k, (w 3 : ZMod (2 ^ k)) * z 3 =
        (n : ZMod (2 ^ k)) - (w 0 : ZMod (2 ^ k)) * z 0 -
          (w 1 : ZMod (2 ^ k)) * z 1 - (w 2 : ZMod (2 ^ k)) * z 2 := by
      intro z hz
      simp only [twoPowSliceFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      obtain ⟨u, _, _, hu_eq, hdvd⟩ := hz
      have h0' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 ^ k)).mpr hdvd
      unfold stdInner at h0'
      rw [Fin.sum_univ_four] at h0'
      push_cast at h0'
      simp_rw [← hu_eq] at h0'
      linear_combination h0'
    have h3' : (w 3 : ZMod (2 ^ k)) * z₁ 3 = (w 3 : ZMod (2 ^ k)) * z₂ 3 := by
      rw [hlin z₁ hz₁, hlin z₂ hz₂, h0, h1, h2]
    have h3 : z₁ 3 = z₂ 3 := by
      have hm := congrArg (fun a => ((uUnit⁻¹ : Units (ZMod (2 ^ k))) : ZMod (2 ^ k)) * a) h3'
      rw [← huUnit] at hm
      simp only [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul] at hm
      exact hm
    funext i; fin_cases i <;> assumption
  by_cases hk5 : k < 5
  · have hcard3 : ((Finset.univ : Finset (ZMod (2 ^ k) × ZMod (2 ^ k) × ZMod (2 ^ k)))).card =
        (2 ^ k) ^ 3 := by
      simp [Fintype.card_prod, ZMod.card]; ring
    have hle : (twoPowSliceFinset w n k).card ≤ (2 ^ k) ^ 3 := by
      rw [← hcard3]
      refine Finset.card_le_card_of_injOn (fun z => (z 0, z 1, z 2))
        (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
        (fun z₁ hz₁ z₂ hz₂ heq => by
          dsimp only at heq
          exact hz3_uniq z₁ (Finset.mem_coe.mp hz₁) z₂ (Finset.mem_coe.mp hz₂)
            (congrArg Prod.fst heq) (congrArg (fun a => a.2.1) heq) (congrArg (fun a => a.2.2) heq))
    have hpow : (2 ^ k) ^ 3 ≤ 32 * (2 ^ k) ^ 2 := by
      have h2k : 2 ^ k ≤ 32 := by
        calc 2 ^ k ≤ 2 ^ 5 := Nat.pow_le_pow_right (by decide) (by omega)
          _ = 32 := by decide
      calc (2 ^ k) ^ 3 = 2 ^ k * (2 ^ k) ^ 2 := by ring
        _ ≤ 32 * (2 ^ k) ^ 2 := Nat.mul_le_mul_right _ h2k
    exact le_trans hle hpow
  · push Not at hk5
    let uInv : ℤ := (((uUnit⁻¹ : Units (ZMod (2 ^ k))) : ZMod (2 ^ k)).val : ℤ)
    have huInv_spec : ((2 ^ k : ℕ) : ℤ) ∣ (uInv * w 3 - 1) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      dsimp only [uInv]
      rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_one,
        ← huUnit, ← Units.val_mul, inv_mul_cancel, Units.val_one, sub_self]
    let j := k - 2
    have hj3 : 3 ≤ j := by omega
    have hjk : j + 2 = k := by omega
    have hdvd_jk : 2 ^ j ∣ 2 ^ k := pow_dvd_pow 2 (by omega)
    have : NeZero (2 ^ j) := ⟨pow_ne_zero j (by decide)⟩
    let ρ : (Fin 4 → ZMod (2 ^ k)) → ZMod (2 ^ j) × ZMod (2 ^ j) × ZMod (2 ^ j) :=
      fun z => (ZMod.castHom hdvd_jk (ZMod (2 ^ j)) (z 0),
                ZMod.castHom hdvd_jk (ZMod (2 ^ j)) (z 1),
                ZMod.castHom hdvd_jk (ZMod (2 ^ j)) (z 2))
    have hmaps_S : ∀ z ∈ twoPowSliceFinset w n k, ρ z ∈ twoPowEvenSol w n uInv j := by
      intro z hz
      simp only [twoPowSliceFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      obtain ⟨u, hFu, hprimu, hu_eq, hlin_dvd⟩ := hz
      have hcast_u : ∀ i : Fin 4,
          ((2 ^ j : ℕ) : ℤ) ∣ (u i - ((ZMod.castHom hdvd_jk (ZMod (2 ^ j)) (z i)).val : ℤ)) := by
        intro i
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast,
          ZMod.natCast_zmod_val, hu_eq i, map_intCast, sub_self]
      have hinv := twoPow_inv_mod w n uInv (r := j) (by omega) (hcast_u 0) (hcast_u 1) (hcast_u 2)
      have hy3_u : ((2 ^ k : ℕ) : ℤ) ∣ (twoPowY3 w n uInv (u 0) (u 1) (u 2) - u 3) := by
        have hident : twoPowY3 w n uInv (u 0) (u 1) (u 2) - u 3 =
            -uInv * (stdInner w u - n) + u 3 * (uInv * w 3 - 1) := by
          dsimp only [twoPowY3, stdInner]
          rw [Fin.sum_univ_four]
          ring
        rw [hident]
        exact dvd_add (dvd_mul_of_dvd_right hlin_dvd _) (dvd_mul_of_dvd_right huInv_spec _)
      obtain ⟨tu, htu⟩ := hy3_u
      have hy3_eq : twoPowY3 w n uInv (u 0) (u 1) (u 2) = u 3 + ((2 ^ k : ℕ) : ℤ) * tu := by linarith
      have hGu_dvd : ((2 ^ (j + 2) : ℕ) : ℤ) ∣ twoPowG2 w n uInv (u 0) (u 1) (u 2) := by
        rw [hjk]
        dsimp only [twoPowG2]
        rw [hy3_eq]
        have hdiff : descartesForm ![u 0, u 1, u 2, u 3 + ((2 ^ k : ℕ) : ℤ) * tu] =
            descartesForm u + ((2 ^ k : ℕ) : ℤ) *
              (2 * tu * (u 3 - u 0 - u 1 - u 2) + ((2 ^ k : ℕ) : ℤ) * tu ^ 2) := by
          unfold descartesForm
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          ring
        rw [hdiff, hFu, zero_add]
        exact dvd_mul_right _ _
      have h4k : (4 : ℤ) ∣ ((2 ^ k : ℕ) : ℤ) := by
        have : 2 ^ 2 ∣ 2 ^ k := pow_dvd_pow 2 (by omega)
        exact_mod_cast this
      obtain ⟨d3, hd3⟩ : (4 : ℤ) ∣ (twoPowY3 w n uInv (u 0) (u 1) (u 2) - u 3) :=
        dvd_trans h4k ⟨tu, htu⟩
      have hy3_4 : twoPowY3 w n uInv (u 0) (u 1) (u 2) = u 3 + 4 * d3 := by linarith
      have hpn := prim_null_even_and_gradOdd hFu hprimu
      have hev_u : twoPowEvenS w n uInv (u 0) (u 1) (u 2) := by
        dsimp only [twoPowEvenS]; rw [hy3_4]; omega
      have hgrad_u : twoPowGradO w n uInv (u 0) (u 1) (u 2) := by
        dsimp only [twoPowGradO]; rw [hy3_4]; have := hpn.2; dsimp only at this; omega
      simp only [twoPowEvenSol, Finset.mem_filter, Finset.mem_univ, true_and]
      have hev_ρ : twoPowEvenS w n uInv (ρ z).1.val (ρ z).2.1.val (ρ z).2.2.val := hinv.1.mpr hev_u
      exact ⟨(hinv.2.2 hev_ρ).mpr hGu_dvd, hev_ρ, (hinv.2.1 hev_ρ).mpr hgrad_u⟩
    have hfiber_S : ∀ y ∈ twoPowEvenSol w n uInv j,
        ((twoPowSliceFinset w n k).filter fun z => ρ z = y).card ≤ 64 := by
      intro y _
      have hcard64 : ((Finset.univ : Finset (Fin 4 × Fin 4 × Fin 4))).card = 64 := by decide
      rw [← hcard64]
      have hdiv_lt : ∀ a : ZMod (2 ^ k), a.val / 2 ^ j < 4 := by
        intro a
        have hlt : a.val < 2 ^ j * 4 :=
          Nat.lt_of_lt_of_eq (ZMod.val_lt a) (show 2 ^ k = 2 ^ j * 4 by rw [← hjk, pow_add]; norm_num)
        exact Nat.div_lt_of_lt_mul hlt
      refine Finset.card_le_card_of_injOn
        (fun z => (⟨(z 0).val / 2 ^ j, hdiv_lt (z 0)⟩,
                   ⟨(z 1).val / 2 ^ j, hdiv_lt (z 1)⟩,
                   ⟨(z 2).val / 2 ^ j, hdiv_lt (z 2)⟩))
        (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
        (fun z₁ hz₁ z₂ hz₂ heq => ?_)
      dsimp only at heq
      simp only [Finset.mem_coe, Finset.mem_filter] at hz₁ hz₂
      have hcoord : ∀ (a₁ a₂ : ZMod (2 ^ k)) (b : ZMod (2 ^ j)),
          ZMod.castHom hdvd_jk (ZMod (2 ^ j)) a₁ = b →
          ZMod.castHom hdvd_jk (ZMod (2 ^ j)) a₂ = b →
          a₁.val / 2 ^ j = a₂.val / 2 ^ j → a₁ = a₂ := by
        intro a₁ a₂ b h1 h2 hq
        have hmod_eq : ∀ a : ZMod (2 ^ k),
            ZMod.castHom hdvd_jk (ZMod (2 ^ j)) a = b → a.val % 2 ^ j = b.val := by
          intro a ha
          rw [← ha]
          have hc : ((a.val : ℕ) : ZMod (2 ^ j)) = ZMod.castHom hdvd_jk (ZMod (2 ^ j)) a := by
            rw [← map_natCast (ZMod.castHom hdvd_jk (ZMod (2 ^ j))) a.val, ZMod.natCast_zmod_val]
          rw [← hc, ZMod.val_natCast]
        have hm1 := hmod_eq a₁ h1
        have hm2 := hmod_eq a₂ h2
        have d1 := Nat.div_add_mod a₁.val (2 ^ j)
        have d2 := Nat.div_add_mod a₂.val (2 ^ j)
        exact ZMod.val_injective _ (by rw [← d1, ← d2, hq, hm1, hm2])
      exact hz3_uniq z₁ hz₁.1 z₂ hz₂.1
        (hcoord _ _ y.1 (congrArg Prod.fst hz₁.2) (congrArg Prod.fst hz₂.2)
          (congrArg Fin.val (congrArg Prod.fst heq)))
        (hcoord _ _ y.2.1 (congrArg (fun a => a.2.1) hz₁.2) (congrArg (fun a => a.2.1) hz₂.2)
          (congrArg Fin.val (congrArg (fun a => a.2.1) heq)))
        (hcoord _ _ y.2.2 (congrArg (fun a => a.2.2) hz₁.2) (congrArg (fun a => a.2.2) hz₂.2)
          (congrArg Fin.val (congrArg (fun a => a.2.2) heq)))
    calc (twoPowSliceFinset w n k).card
        = ∑ y ∈ twoPowEvenSol w n uInv j,
            ((twoPowSliceFinset w n k).filter fun z => ρ z = y).card :=
          Finset.card_eq_sum_card_fiberwise hmaps_S
      _ ≤ ∑ _y ∈ twoPowEvenSol w n uInv j, 64 := Finset.sum_le_sum hfiber_S
      _ = (twoPowEvenSol w n uInv j).card * 64 := by simp
      _ ≤ (8 * 4 ^ j) * 64 := Nat.mul_le_mul_right 64 (card_twoPowEvenSol_le w hw0 hw1 hw2 n uInv j hj3)
      _ = 32 * 4 ^ (j + 2) := by rw [pow_add]; ring
      _ = 32 * (2 ^ k) ^ 2 := by
          rw [hjk, show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, mul_comm 2 k, pow_mul]

private theorem card_orbitSlice_two_pow_le (v : Fin 4 → ℤ) (hF : descartesForm v = 0)
    (hprim : IsPrimitiveQuadruple v) (x y n : ℤ) (k : ℕ) :
    (orbitSlice v (wVec x y) n (2 ^ k) (Nat.one_le_pow k 2 (by decide))).card ≤
      32 * (2 ^ k) ^ 2 := by
  classical
  have : NeZero (2 ^ k) := ⟨pow_ne_zero k (by decide)⟩
  have hsub_gen : ∀ (σ : Equiv.Perm (Fin 4)),
      (∀ u : Fin 4 → ℤ, descartesForm (fun i => u (σ i)) = descartesForm u) →
      (orbitSlice v (wVec x y) n (2 ^ k) (Nat.one_le_pow k 2 (by decide))).card ≤
        (twoPowSliceFinset (fun i => wVec x y (σ i)) n k).card := by
    intro σ hσ
    refine Finset.card_le_card_of_injOn (fun z i => z (σ i)) (fun z hz => ?_)
      (fun z₁ _ z₂ _ heq => ?_)
    · simp only [orbitSlice, twoPowSliceFinset, Finset.mem_coe, Finset.mem_filter,
        Finset.mem_univ, true_and] at hz ⊢
      obtain ⟨γ, rfl⟩ := (mem_orbitModFinset_iff v (2 ^ k) _ z).mp hz.1
      refine ⟨fun i => vGamma v γ (σ i), ?_, ?_, ?_, ?_⟩
      · rw [hσ]
        exact (descartesForm_mulVec_of_mem_apollonianGroup (mem_Gamma_iff.mp γ.property).1 v).trans hF
      · intro d hd
        apply isPrimitive_vGamma hprim γ d
        intro i
        simpa using hd (σ.symm i)
      · intro i; exact nc_orbitMap_apply_eq_cast v (2 ^ k) γ (σ i)
      · have hstd : stdInner (fun i => wVec x y (σ i)) (fun i => vGamma v γ (σ i)) =
            stdInner (wVec x y) (vGamma v γ) := by
          unfold stdInner
          exact Equiv.sum_comp σ (fun i => wVec x y i * vGamma v γ i)
        rw [hstd, ← ZMod.intCast_zmod_eq_zero_iff_dvd, ← nc_inner_orbitMap_eq_cast, hz.2, sub_self]
    · funext i
      have := congrFun heq (σ.symm i)
      simpa using this
  by_cases hy : y % 2 = 0
  · obtain ⟨ty, hty⟩ : ∃ t : ℤ, y = 2 * t := ⟨y / 2, by omega⟩
    refine le_trans (hsub_gen (Equiv.swap 0 3) (fun u => ?_))
      (card_two_pow_odd3_le (fun i => wVec x y (Equiv.swap 0 3 i)) ?_ ?_ ?_ ?_ n k)
    · unfold descartesForm; simp [Equiv.swap_apply_def]; ring
    · change (4 * x ^ 2 + 2 * x * y + y ^ 2 - 1) % 2 = 1
      have h2 : 4 * x ^ 2 + 2 * x * y + y ^ 2 - 1 = 2 * (2 * x ^ 2 + 2 * x * ty + 2 * ty ^ 2 - 1) + 1 := by
        rw [hty]; ring
      rw [h2]; omega
    · change (2 * x * y + y ^ 2) % 2 = 0
      have h2 : 2 * x * y + y ^ 2 = 2 * (2 * x * ty + 2 * ty ^ 2) := by rw [hty]; ring
      rw [h2]; omega
    · change (4 * x ^ 2 + 2 * x * y) % 2 = 0
      have h2 : 4 * x ^ 2 + 2 * x * y = 2 * (2 * x ^ 2 + x * y) := by ring
      rw [h2]; omega
    · change (-2 * x * y) % 2 = 0
      have h2 : -2 * x * y = 2 * (-x * y) := by ring
      rw [h2]; omega
  · obtain ⟨ty, hty⟩ : ∃ t : ℤ, y = 2 * t + 1 := ⟨y / 2, by omega⟩
    refine le_trans (hsub_gen (Equiv.refl (Fin 4)) (fun _ => rfl))
      (card_two_pow_odd3_le (wVec x y) ?_ ?_ ?_ ?_ n k)
    · change (2 * x * y + y ^ 2) % 2 = 1
      have h2 : 2 * x * y + y ^ 2 = 2 * (2 * x * ty + x + 2 * ty ^ 2 + 2 * ty) + 1 := by
        rw [hty]; ring
      rw [h2]; omega
    · change (4 * x ^ 2 + 2 * x * y + y ^ 2 - 1) % 2 = 0
      have h2 : 4 * x ^ 2 + 2 * x * y + y ^ 2 - 1 =
          2 * (2 * x ^ 2 + 2 * x * ty + x + 2 * ty ^ 2 + 2 * ty) := by rw [hty]; ring
      rw [h2]; omega
    · change (4 * x ^ 2 + 2 * x * y) % 2 = 0
      have h2 : 4 * x ^ 2 + 2 * x * y = 2 * (2 * x ^ 2 + x * y) := by ring
      rw [h2]; omega
    · change (-2 * x * y) % 2 = 0
      have h2 : -2 * x * y = 2 * (-x * y) := by ring
      rw [h2]; omega

private theorem card_orbitSlice_odd_le (v : Fin 4 → ℤ) (hF : descartesForm v = 0)
    (hprim : IsPrimitiveQuadruple v) (x y n : ℤ) :
    ∀ m : ℕ, ∀ hm : 1 ≤ m, m % 2 = 1 →
      ((orbitSlice v (wVec x y) n m hm).card : ℝ) ≤
        (m : ℝ) ^ 2 * ∑ b ∈ m.divisors, (1 : ℝ) / (b : ℝ) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm hodd
    by_cases hm1 : m = 1
    · subst hm1
      have hcard : (orbitSlice v (wVec x y) n 1 le_rfl).card ≤ 1 := by
        calc (orbitSlice v (wVec x y) n 1 le_rfl).card
            ≤ Fintype.card (Fin 4 → ZMod 1) := Finset.card_le_univ _
          _ = 1 := by simp
      have hle : ((orbitSlice v (wVec x y) n 1 le_rfl).card : ℝ) ≤ 1 := by exact_mod_cast hcard
      simpa using hle
    · let p := m.minFac
      have hp : p.Prime := Nat.minFac_prime hm1
      have hp_dvd : p ∣ m := Nat.minFac_dvd m
      have hp2 : p ≠ 2 := by
        intro h2
        rw [h2] at hp_dvd
        omega
      let k := m.factorization p
      have hk1 : 1 ≤ k := Nat.Prime.factorization_pos_of_dvd hp (by omega) hp_dvd
      let pk := p ^ k
      let m' := m / pk
      have hpk_dvd : pk ∣ m := Nat.ordProj_dvd m p
      have hprod : pk * m' = m := Nat.mul_div_cancel' hpk_dvd
      have hpk1 : 1 ≤ pk := Nat.one_le_pow k p hp.pos
      have hm'1 : 1 ≤ m' := by
        rcases Nat.eq_zero_or_pos m' with h0 | hpos
        · rw [h0, mul_zero] at hprod; omega
        · exact hpos
      have hcop : Nat.Coprime pk m' :=
        (Nat.coprime_ordCompl hp (by omega : m ≠ 0)).pow_left k
      have hm'_odd : m' % 2 = 1 := by
        have hnot2 : ¬ 2 ∣ m' := fun h2 => by
          have h2m : 2 ∣ m := dvd_trans h2 ⟨pk, by linarith⟩
          omega
        omega
      have hpk_gt1 : 1 < pk := one_lt_pow₀ hp.one_lt (by omega)
      have hm'_lt : m' < m := by
        calc m' = 1 * m' := (one_mul m').symm
          _ < pk * m' := Nat.mul_lt_mul_of_pos_right hpk_gt1 hm'1
          _ = m := hprod
      have hmul_le : ((orbitSlice v (wVec x y) n m hm).card : ℝ) ≤
          ((orbitSlice v (wVec x y) n pk hpk1).card : ℝ) *
            ((orbitSlice v (wVec x y) n m' hm'1).card : ℝ) := by
        have hnat := card_orbitSlice_mul_le v (wVec x y) n hpk1 hm'1 hcop
        rw [card_orbitSlice_congr v (wVec x y) n hprod.symm hm (Nat.mul_pos hpk1 hm'1)]
        exact_mod_cast hnat
      have hpk_le : ((orbitSlice v (wVec x y) n pk hpk1).card : ℝ) ≤
          (pk : ℝ) ^ 2 * ∑ a ∈ pk.divisors, (1 : ℝ) / (a : ℝ) := by
        have h1 : ((orbitSlice v (wVec x y) n pk hpk1).card : ℝ) ≤
            ((p : ℝ) ^ 2 + (p : ℝ)) * (p : ℝ) ^ (2 * (k - 1)) := by
          exact_mod_cast card_orbitSlice_odd_prime_pow_le v hF hprim x y n hp hp2 hk1
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
        have h1p_sub : ({1, p} : Finset ℕ) ⊆ pk.divisors := by
          intro a ha
          rw [Finset.mem_insert, Finset.mem_singleton] at ha
          rw [Nat.mem_divisors]
          rcases ha with rfl | rfl
          · exact ⟨one_dvd _, by omega⟩
          · exact ⟨dvd_pow_self p (by omega), by omega⟩
        have h1p_sum : (1 : ℝ) + 1 / (p : ℝ) ≤ ∑ a ∈ pk.divisors, (1 : ℝ) / (a : ℝ) := by
          calc (1 : ℝ) + 1 / (p : ℝ)
              = ∑ a ∈ ({1, p} : Finset ℕ), (1 : ℝ) / (a : ℝ) := by
                rw [Finset.sum_pair hp.ne_one.symm]; norm_num
            _ ≤ ∑ a ∈ pk.divisors, (1 : ℝ) / (a : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg h1p_sub (fun _ _ _ => by positivity)
        have hpow_eq : ((p : ℝ) ^ 2 + (p : ℝ)) * (p : ℝ) ^ (2 * (k - 1)) =
            (pk : ℝ) ^ 2 * (1 + 1 / (p : ℝ)) := by
          have hk_eq : 2 * (k - 1) + 2 = 2 * k := by omega
          have hpk_cast : (pk : ℝ) = (p : ℝ) ^ k := by dsimp only [pk]; push_cast; rfl
          rw [hpk_cast, ← pow_mul, mul_comm k 2, ← hk_eq, pow_add]
          field_simp [hp_pos.ne']
        rw [hpow_eq] at h1
        exact le_trans h1 (mul_le_mul_of_nonneg_left h1p_sum (by positivity))
      have hm'_le := ih m' hm'_lt hm'1 hm'_odd
      have hdiv_mul : (∑ a ∈ pk.divisors, (1 : ℝ) / (a : ℝ)) *
          (∑ b ∈ m'.divisors, (1 : ℝ) / (b : ℝ)) =
          ∑ c ∈ m.divisors, (1 : ℝ) / (c : ℝ) := by
        rw [Finset.sum_mul_sum, ← Finset.sum_product']
        refine Finset.sum_bij (fun ab _ => ab.1 * ab.2) ?_ ?_ ?_ ?_
        · intro ab hab
          simp only [Finset.mem_product, Nat.mem_divisors] at hab
          rw [Nat.mem_divisors, ← hprod]
          exact ⟨mul_dvd_mul hab.1.1 hab.2.1, mul_ne_zero hab.1.2 hab.2.2⟩
        · intro ab₁ hab₁ ab₂ hab₂ heq
          simp only [Finset.mem_product, Nat.mem_divisors] at hab₁ hab₂
          have hcop12 : Nat.Coprime ab₁.1 ab₂.2 :=
            hcop.coprime_dvd_left hab₁.1.1 |>.coprime_dvd_right hab₂.2.1
          have hcop21 : Nat.Coprime ab₂.1 ab₁.2 :=
            hcop.coprime_dvd_left hab₂.1.1 |>.coprime_dvd_right hab₁.2.1
          have hd1 : ab₁.1 ∣ ab₂.1 := hcop12.dvd_of_dvd_mul_right ⟨ab₁.2, heq.symm⟩
          have hd2 : ab₂.1 ∣ ab₁.1 := hcop21.dvd_of_dvd_mul_right ⟨ab₂.2, heq⟩
          have h1 : ab₁.1 = ab₂.1 := Nat.dvd_antisymm hd1 hd2
          have h1_pos : 0 < ab₁.1 := Nat.pos_of_dvd_of_pos hab₁.1.1 (by omega)
          have h2 : ab₁.2 = ab₂.2 := mul_left_cancel₀ h1_pos.ne' (h1 ▸ heq)
          exact Prod.ext h1 h2
        · intro c hc
          rw [← hprod] at hc
          obtain ⟨⟨⟨a, b⟩, hab⟩, _, rfl⟩ := Finset.mem_map.mp (hcop.divisors_mul ▸ hc)
          exact ⟨(a, b), hab, rfl⟩
        · intro ab _
          push_cast; ring
      calc ((orbitSlice v (wVec x y) n m hm).card : ℝ)
          ≤ ((orbitSlice v (wVec x y) n pk hpk1).card : ℝ) *
              ((orbitSlice v (wVec x y) n m' hm'1).card : ℝ) := hmul_le
        _ ≤ ((pk : ℝ) ^ 2 * ∑ a ∈ pk.divisors, (1 : ℝ) / (a : ℝ)) *
              ((m' : ℝ) ^ 2 * ∑ b ∈ m'.divisors, (1 : ℝ) / (b : ℝ)) :=
            mul_le_mul hpk_le hm'_le (Nat.cast_nonneg _) (by positivity)
        _ = ((pk : ℝ) * (m' : ℝ)) ^ 2 *
              ((∑ a ∈ pk.divisors, (1 : ℝ) / (a : ℝ)) *
                (∑ b ∈ m'.divisors, (1 : ℝ) / (b : ℝ))) := by ring
        _ = (m : ℝ) ^ 2 * ∑ c ∈ m.divisors, (1 : ℝ) / (c : ℝ) := by
            rw [hdiv_mul, ← Nat.cast_mul, hprod]

private theorem card_orbitSlice_le (v : Fin 4 → ℤ) (hF : descartesForm v = 0)
    (hprim : IsPrimitiveQuadruple v) (x y n : ℤ) (d : ℕ) (hd : 1 ≤ d) :
    ((orbitSlice v (wVec x y) n d hd).card : ℝ) ≤
      32 * (d : ℝ) ^ 2 * ∑ b ∈ d.divisors, (1 : ℝ) / (b : ℝ) := by
  let k := d.factorization 2
  let d2 := 2 ^ k
  let m := d / d2
  have hd2_dvd : d2 ∣ d := Nat.ordProj_dvd d 2
  have hprod : d2 * m = d := Nat.mul_div_cancel' hd2_dvd
  have hd2_1 : 1 ≤ d2 := Nat.one_le_pow k 2 (by decide)
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · rw [h0, mul_zero] at hprod; omega
    · exact hpos
  have hcop : Nat.Coprime d2 m :=
    (Nat.coprime_ordCompl Nat.prime_two (by omega : d ≠ 0)).pow_left k
  have hm_odd : m % 2 = 1 := by
    have hnot2 : ¬ 2 ∣ m := Nat.not_dvd_ordCompl Nat.prime_two (by omega)
    omega
  have hmul_le : ((orbitSlice v (wVec x y) n d hd).card : ℝ) ≤
      ((orbitSlice v (wVec x y) n d2 hd2_1).card : ℝ) *
        ((orbitSlice v (wVec x y) n m hm1).card : ℝ) := by
    have hnat := card_orbitSlice_mul_le v (wVec x y) n hd2_1 hm1 hcop
    rw [card_orbitSlice_congr v (wVec x y) n hprod.symm hd (Nat.mul_pos hd2_1 hm1)]
    exact_mod_cast hnat
  have h2_le : ((orbitSlice v (wVec x y) n d2 hd2_1).card : ℝ) ≤ 32 * (d2 : ℝ) ^ 2 := by
    exact_mod_cast card_orbitSlice_two_pow_le v hF hprim x y n k
  have hm_le := card_orbitSlice_odd_le v hF hprim x y n m hm1 hm_odd
  have hdiv_sub : m.divisors ⊆ d.divisors := by
    intro b hb
    rw [Nat.mem_divisors] at hb ⊢
    exact ⟨dvd_trans hb.1 ⟨d2, by linarith⟩, by omega⟩
  have hdiv_le : ∑ b ∈ m.divisors, (1 : ℝ) / (b : ℝ) ≤ ∑ b ∈ d.divisors, (1 : ℝ) / (b : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hdiv_sub (fun _ _ _ => by positivity)
  calc ((orbitSlice v (wVec x y) n d hd).card : ℝ)
      ≤ ((orbitSlice v (wVec x y) n d2 hd2_1).card : ℝ) *
          ((orbitSlice v (wVec x y) n m hm1).card : ℝ) := hmul_le
    _ ≤ (32 * (d2 : ℝ) ^ 2) * ((m : ℝ) ^ 2 * ∑ b ∈ m.divisors, (1 : ℝ) / (b : ℝ)) :=
        mul_le_mul h2_le hm_le (Nat.cast_nonneg _) (by positivity)
    _ = 32 * ((d2 : ℝ) * (m : ℝ)) ^ 2 * ∑ b ∈ m.divisors, (1 : ℝ) / (b : ℝ) := by ring
    _ = 32 * (d : ℝ) ^ 2 * ∑ b ∈ m.divisors, (1 : ℝ) / (b : ℝ) := by
        rw [← Nat.cast_mul, hprod]
    _ ≤ 32 * (d : ℝ) ^ 2 * ∑ b ∈ d.divisors, (1 : ℝ) / (b : ℝ) :=
        mul_le_mul_of_nonneg_left hdiv_le (by positivity)

private theorem sum_d_mul_orbitSlice_le (v : Fin 4 → ℤ) (hF : descartesForm v = 0)
    (hprim : IsPrimitiveQuadruple v) (x y n : ℤ) {Q₀ : ℝ} (hQ₀ : 1 ≤ Q₀) :
    (∑ q ∈ Finset.Ico 1 ⌈Q₀⌉₊, ∑ d ∈ q.divisors,
      if hd : 1 ≤ d then (d : ℝ) * ((orbitSlice v (wVec x y) n d hd).card : ℝ) else 0) ≤
      128 * Q₀ ^ 4 := by
  let M : ℕ := ⌈Q₀⌉₊
  have h1 : (∑ q ∈ Finset.Ico 1 M, ∑ d ∈ q.divisors,
      if hd : 1 ≤ d then (d : ℝ) * ((orbitSlice v (wVec x y) n d hd).card : ℝ) else 0) ≤
      32 * ∑ q ∈ Finset.Ico 1 M, ∑ d ∈ q.divisors,
        (d : ℝ) ^ 3 * ∑ b ∈ d.divisors, (1 : ℝ) / (b : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd_mem => ?_
    have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd_mem
    simp only [hd1, ↓reduceDIte]
    have hbd := card_orbitSlice_le v hF hprim x y n d hd1
    calc (d : ℝ) * ((orbitSlice v (wVec x y) n d hd1).card : ℝ)
        ≤ (d : ℝ) * (32 * (d : ℝ) ^ 2 * ∑ b ∈ d.divisors, (1 : ℝ) / (b : ℝ)) :=
          mul_le_mul_of_nonneg_left hbd (Nat.cast_nonneg _)
      _ = 32 * ((d : ℝ) ^ 3 * ∑ b ∈ d.divisors, (1 : ℝ) / (b : ℝ)) := by ring
  have htriple :
      (∑ q ∈ Finset.Ico 1 M, ∑ d ∈ q.divisors,
        (d : ℝ) ^ 3 * ∑ b ∈ d.divisors, (1 : ℝ) / (b : ℝ)) ≤ 4 * Q₀ ^ 4 := by
    let T := ((Finset.Ico 1 M) ×ˢ (Finset.Ico 1 M) ×ˢ (Finset.Ico 1 M)).filter
      fun t => t.1 * t.2.1 * t.2.2 < M
    have hrew : (∑ q ∈ Finset.Ico 1 M, ∑ d ∈ q.divisors,
        (d : ℝ) ^ 3 * ∑ b ∈ d.divisors, (1 : ℝ) / (b : ℝ)) =
        ∑ t ∈ T, (t.2.1 : ℝ) ^ 2 * (t.2.2 : ℝ) ^ 3 := by
      have hsigma :
          (∑ q ∈ Finset.Ico 1 M, ∑ d ∈ q.divisors,
            (d : ℝ) ^ 3 * ∑ b ∈ d.divisors, (1 : ℝ) / (b : ℝ)) =
          ∑ x ∈ (Finset.Ico 1 M).sigma (fun q => q.divisors.sigma (fun d => d.divisors)),
            ((x.2.1 : ℝ) ^ 3 / (x.2.2 : ℝ)) := by
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by ring
      rw [hsigma]
      refine Finset.sum_bij
        (fun x _ => (x.1 / x.2.1, x.2.2, x.2.1 / x.2.2))
        (fun x hx => ?_) (fun x₁ hx₁ x₂ hx₂ heq => ?_)
        (fun t ht => ?_) (fun x hx => ?_)
      · rw [Finset.mem_sigma] at hx
        obtain ⟨hq, hx2⟩ := hx
        rw [Finset.mem_sigma] at hx2
        obtain ⟨hd, hb⟩ := hx2
        have hq1 : 1 ≤ x.1 := (Finset.mem_Ico.mp hq).1
        have hqM : x.1 < M := (Finset.mem_Ico.mp hq).2
        have hdq : x.2.1 ∣ x.1 := Nat.dvd_of_mem_divisors hd
        have hd1 : 1 ≤ x.2.1 := Nat.pos_of_mem_divisors hd
        have hbd : x.2.2 ∣ x.2.1 := Nat.dvd_of_mem_divisors hb
        have hb1 : 1 ≤ x.2.2 := Nat.pos_of_mem_divisors hb
        have hmul_bc : x.2.2 * (x.2.1 / x.2.2) = x.2.1 := Nat.mul_div_cancel' hbd
        have hmul_md : (x.1 / x.2.1) * x.2.1 = x.1 := Nat.div_mul_cancel hdq
        have hm1 : 1 ≤ x.1 / x.2.1 := Nat.div_pos (Nat.le_of_dvd (by omega) hdq) hd1
        have hc1 : 1 ≤ x.2.1 / x.2.2 := Nat.div_pos (Nat.le_of_dvd hd1 hbd) hb1
        have hprod : (x.1 / x.2.1) * x.2.2 * (x.2.1 / x.2.2) = x.1 := by
          rw [mul_assoc, hmul_bc, hmul_md]
        simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]
        refine ⟨⟨⟨hm1, lt_of_le_of_lt (Nat.div_le_self _ _) hqM⟩,
                 ⟨hb1, lt_of_le_of_lt (le_trans (Nat.le_of_dvd hd1 hbd) (Nat.le_of_dvd (by omega) hdq)) hqM⟩,
                 ⟨hc1, lt_of_le_of_lt (le_trans (Nat.div_le_self _ _) (Nat.le_of_dvd (by omega) hdq)) hqM⟩⟩,
                by omega⟩
      · rw [Finset.mem_sigma] at hx₁ hx₂
        have hd1 := Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hx₁.2).1
        have hb1 := Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hx₁.2).2
        have hd2 := Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hx₂.2).1
        have hb2 := Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hx₂.2).2
        have hm_eq : x₁.1 / x₁.2.1 = x₂.1 / x₂.2.1 := congrArg Prod.fst heq
        have hb_eq : x₁.2.2 = x₂.2.2 := congrArg (fun a => a.2.1) heq
        have hc_eq : x₁.2.1 / x₁.2.2 = x₂.2.1 / x₂.2.2 := congrArg (fun a => a.2.2) heq
        have hd_eq : x₁.2.1 = x₂.2.1 := by
          rw [← Nat.mul_div_cancel' hb1, ← Nat.mul_div_cancel' hb2, ← hc_eq, ← hb_eq]
        have hq_eq : x₁.1 = x₂.1 := by
          rw [← Nat.div_mul_cancel hd1, ← Nat.div_mul_cancel hd2, ← hm_eq, ← hd_eq]
        rcases x₁ with ⟨q₁, d₁, b₁⟩
        rcases x₂ with ⟨q₂, d₂, b₂⟩
        dsimp only at hq_eq hd_eq hb_eq
        subst hq_eq; subst hd_eq; subst hb_eq; rfl
      · simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at ht
        obtain ⟨⟨⟨hm1, _⟩, ⟨hb1, _⟩, ⟨hc1, _⟩⟩, hlt⟩ := ht
        let d := t.2.1 * t.2.2
        let q := t.1 * d
        have hd_pos : 0 < d := Nat.mul_pos hb1 hc1
        have hq_pos : 0 < q := Nat.mul_pos hm1 hd_pos
        refine ⟨⟨q, ⟨d, t.2.1⟩⟩, ?_, ?_⟩
        · rw [Finset.mem_sigma]
          refine ⟨Finset.mem_Ico.mpr ⟨hq_pos, by dsimp only [q, d]; rwa [← mul_assoc]⟩, ?_⟩
          rw [Finset.mem_sigma]
          exact ⟨Nat.mem_divisors.mpr ⟨⟨t.1, by dsimp only [q]; ring⟩, hq_pos.ne'⟩,
                 Nat.mem_divisors.mpr ⟨⟨t.2.2, rfl⟩, hd_pos.ne'⟩⟩
        · dsimp only [q, d]
          rw [Nat.mul_div_cancel _ hd_pos, Nat.mul_div_cancel_left _ hb1]
      · rw [Finset.mem_sigma] at hx
        have hb := (Finset.mem_sigma.mp hx.2).2
        have hbd : x.2.2 ∣ x.2.1 := Nat.dvd_of_mem_divisors hb
        have hb_pos : (0 : ℝ) < (x.2.2 : ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors hb
        have hmul : (x.2.1 : ℝ) = (x.2.2 : ℝ) * ((x.2.1 / x.2.2 : ℕ) : ℝ) := by
          exact_mod_cast (Nat.mul_div_cancel' hbd).symm
        rw [hmul]
        field_simp [hb_pos.ne']
    rw [hrew]
    calc ∑ t ∈ T, (t.2.1 : ℝ) ^ 2 * (t.2.2 : ℝ) ^ 3
        = ∑ m ∈ Finset.Ico 1 M, ∑ b ∈ Finset.Ico 1 M,
            ∑ c ∈ (Finset.Ico 1 M).filter (fun c => m * b * c < M),
              (b : ℝ) ^ 2 * (c : ℝ) ^ 3 := by
          dsimp only [T]
          rw [Finset.sum_filter, Finset.sum_product]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.sum_product]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_filter]
      _ ≤ ∑ m ∈ Finset.Ico 1 M, ∑ b ∈ Finset.Ico 1 M,
            Q₀ ^ 4 * (1 / (m : ℝ) ^ 2) * (1 / (b : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun b hb => ?_
          have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
          have hb1 : 1 ≤ b := (Finset.mem_Ico.mp hb).1
          have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
          have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
          let R : ℝ := Q₀ / ((m : ℝ) * (b : ℝ))
          have hR_pos : 0 < R := div_pos (by linarith) (mul_pos hm_pos hb_pos)
          let C := (Finset.Ico 1 M).filter (fun c => m * b * c < M)
          have hC_sub : C ⊆ Finset.Icc 1 ⌊R⌋₊ := by
            intro c hc
            simp only [C, Finset.mem_filter, Finset.mem_Ico] at hc
            have hlt_Q : ((m * b * c : ℕ) : ℝ) < Q₀ := Nat.lt_ceil.mp hc.2
            push_cast at hlt_Q
            have hc_lt : (c : ℝ) < R := (lt_div_iff₀ (mul_pos hm_pos hb_pos)).mpr (by linarith)
            exact Finset.mem_Icc.mpr ⟨hc.1.1, Nat.le_floor hc_lt.le⟩
          have hC_card : (C.card : ℝ) ≤ R := by
            calc (C.card : ℝ) ≤ ((Finset.Icc 1 ⌊R⌋₊).card : ℝ) := by
                  exact_mod_cast Finset.card_le_card hC_sub
              _ = (⌊R⌋₊ : ℝ) := by rw [Nat.card_Icc]; simp
              _ ≤ R := Nat.floor_le hR_pos.le
          have hsum_c : ∑ c ∈ C, (c : ℝ) ^ 3 ≤ R ^ 4 := by
            calc ∑ c ∈ C, (c : ℝ) ^ 3
                ≤ ∑ _c ∈ C, R ^ 3 := Finset.sum_le_sum fun c hc => by
                  have hc_le : (c : ℝ) ≤ R := by
                    have := Finset.mem_Icc.mp (hC_sub hc)
                    exact le_trans (by exact_mod_cast this.2) (Nat.floor_le hR_pos.le)
                  exact pow_le_pow_left₀ (Nat.cast_nonneg _) hc_le 3
              _ = (C.card : ℝ) * R ^ 3 := by simp
              _ ≤ R * R ^ 3 := mul_le_mul_of_nonneg_right hC_card (by positivity)
              _ = R ^ 4 := by ring
          have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
          have hm2_le_m4 : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 4 := by
            have h1 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
            nlinarith [sq_nonneg (m : ℝ)]
          calc ∑ c ∈ C, (b : ℝ) ^ 2 * (c : ℝ) ^ 3
              = (b : ℝ) ^ 2 * ∑ c ∈ C, (c : ℝ) ^ 3 := (Finset.mul_sum _ _ _).symm
            _ ≤ (b : ℝ) ^ 2 * R ^ 4 := mul_le_mul_of_nonneg_left hsum_c (by positivity)
            _ = Q₀ ^ 4 * (1 / (m : ℝ) ^ 4) * (1 / (b : ℝ) ^ 2) := by
                dsimp only [R]; field_simp [hm_pos.ne', hb_pos.ne']
            _ ≤ Q₀ ^ 4 * (1 / (m : ℝ) ^ 2) * (1 / (b : ℝ) ^ 2) := by
                have hinv : (1 : ℝ) / (m : ℝ) ^ 4 ≤ 1 / (m : ℝ) ^ 2 :=
                  one_div_le_one_div_of_le (by positivity) hm2_le_m4
                have hnonneg1 : 0 ≤ Q₀ ^ 4 := by positivity
                have hnonneg2 : 0 ≤ (1 : ℝ) / (b : ℝ) ^ 2 := by positivity
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hinv hnonneg1) hnonneg2
      _ = Q₀ ^ 4 * (∑ m ∈ Finset.Ico 1 M, (1 : ℝ) / (m : ℝ) ^ 2) *
            (∑ b ∈ Finset.Ico 1 M, (1 : ℝ) / (b : ℝ) ^ 2) := by
          calc ∑ m ∈ Finset.Ico 1 M, ∑ b ∈ Finset.Ico 1 M,
                Q₀ ^ 4 * (1 / (m : ℝ) ^ 2) * (1 / (b : ℝ) ^ 2)
              = ∑ m ∈ Finset.Ico 1 M,
                  (Q₀ ^ 4 * (1 / (m : ℝ) ^ 2)) * ∑ b ∈ Finset.Ico 1 M, (1 / (b : ℝ) ^ 2) :=
                Finset.sum_congr rfl fun m _ => (Finset.mul_sum _ _ _).symm
            _ = (∑ m ∈ Finset.Ico 1 M, Q₀ ^ 4 * (1 / (m : ℝ) ^ 2)) *
                  ∑ b ∈ Finset.Ico 1 M, (1 / (b : ℝ) ^ 2) := (Finset.sum_mul _ _ _).symm
            _ = Q₀ ^ 4 * (∑ m ∈ Finset.Ico 1 M, (1 : ℝ) / (m : ℝ) ^ 2) *
                  (∑ b ∈ Finset.Ico 1 M, (1 : ℝ) / (b : ℝ) ^ 2) := by
                rw [← Finset.mul_sum]
      _ ≤ Q₀ ^ 4 * 2 * 2 := by
          have hm2 := sum_inv_sq_Ico_le_two M
          have h0 : 0 ≤ ∑ m ∈ Finset.Ico 1 M, (1 : ℝ) / (m : ℝ) ^ 2 :=
            Finset.sum_nonneg fun _ _ => by positivity
          exact mul_le_mul (mul_le_mul_of_nonneg_left hm2 (by positivity)) hm2 h0 (by positivity)
      _ = 4 * Q₀ ^ 4 := by ring
  linarith

private theorem hatFn_nonneg (x : ℝ) : 0 ≤ Sec3.hatFn x :=
  le_max_left _ _

private theorem hatFn_le_one (x : ℝ) : Sec3.hatFn x ≤ 1 := by
  unfold Sec3.hatFn
  refine max_le zero_le_one ?_
  rcases le_or_gt 0 x with h | h
  · exact le_trans (min_le_right _ _) (by linarith)
  · exact le_trans (min_le_left _ _) (by linarith)

private theorem abs_moebius_le_one (n : ℕ) : |((ArithmeticFunction.moebius n : ℤ) : ℝ)| ≤ 1 := by
  rcases ArithmeticFunction.moebius_eq_or n with h | h | h <;> rw [h] <;> norm_num

private theorem orbitMap_eq_iff_inv_mul_mem_stabMod (v : Fin 4 → ℤ) (d : ℕ) (g γ : Gamma) :
    orbitMap v d γ = orbitMap v d g ↔ g⁻¹ * γ ∈ stabMod v d := by
  constructor
  · intro h
    rw [mem_stabMod_iff]
    unfold orbitMap
    rw [map_mul, Units.val_mul, ← Matrix.mulVec_mulVec]
    change (Sec2.reduceMod d g⁻¹).val.mulVec (orbitMap v d γ) = fun i => (v i : ZMod d)
    rw [h]
    unfold orbitMap
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one,
      Matrix.one_mulVec]
  · intro h
    rw [mem_stabMod_iff] at h
    have h1 := congrArg ((Sec2.reduceMod d g).val.mulVec) h
    unfold orbitMap at h1 ⊢
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul, ← mul_assoc, mul_inv_cancel, one_mul]
      at h1
    exact h1

private theorem intervalIntegral_finset_sum_complex_ab {ι : Type} (s : Finset ι) (a b : ℝ)
    (f : ι → ℝ → ℂ) (hf : ∀ i ∈ s, Continuous (f i)) :
    (∫ β in a..b, ∑ i ∈ s, f i β) = ∑ i ∈ s, ∫ β in a..b, f i β := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert x s hx ih =>
    have hfx : Continuous (f x) := hf x (Finset.mem_insert_self x s)
    have hfs : Continuous (fun β => ∑ i ∈ s, f i β) :=
      continuous_finset_sum_complex s f fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert hx]
    rw [intervalIntegral.integral_add (hfx.intervalIntegrable a b) (hfs.intervalIntegrable a b),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private theorem integral_hatFn_eChar_eq_intervalIntegral {a : ℝ} (ha : 0 < a) (t : ℝ) :
    (∫ β : ℝ, (Sec3.hatFn (a * β) : ℂ) * eChar (β * t)) =
      ∫ β in (-a⁻¹)..a⁻¹, (Sec3.hatFn (a * β) : ℂ) * eChar (β * t) := by
  have hle : -a⁻¹ ≤ a⁻¹ := by linarith [inv_pos.mpr ha]
  rw [intervalIntegral.integral_of_le hle]
  symm
  refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun β hβ => ?_
  have habs : 1 ≤ |a * β| := by
    rw [abs_mul, abs_of_pos ha]
    have hge : a⁻¹ ≤ |β| := by
      simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hβ
      rcases hβ with h1 | h2
      · rw [abs_of_nonpos (by linarith [inv_pos.mpr ha])]; linarith
      · rw [abs_of_pos (lt_trans (inv_pos.mpr ha) h2)]; linarith
    have hmul := mul_le_mul_of_nonneg_left hge ha.le
    rwa [mul_inv_cancel₀ ha.ne'] at hmul
  rw [hatFn_eq_zero_of_one_le_abs habs, Complex.ofReal_zero, zero_mul]

end Sec6bSliceHelpers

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
  intro w
  classical
  obtain ⟨a_exp, b_exp, d_exp, _, _, _, hPeq, _, hAt5⟩ := hP
  have hb_le : b_exp ≤ P.Θ₁ := by
    have hΘ : P.Θ₁ = max b_exp d_exp := by rw [hPeq]; rfl
    rw [hΘ]
    exact le_max_left b_exp d_exp
  obtain ⟨B₁, c₁, hB₁, _, N₁, hN₁, hmain⟩ := hAt5 v₀ hv₀ j
  obtain ⟨N₂, hN₂, hK⟩ := two_mul_K0_le_T2_rpow P hgap
  refine ⟨256 * B₁, by positivity, max N₁ N₂, le_trans hN₂ (le_max_right _ _),
    fun N hN x y hx hy n => ?_⟩
  have hN_ge1 : 1 ≤ N := le_trans (le_trans hN₂ (le_max_right _ _)) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ge_one : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge1
  have hT_ge1 : 1 ≤ Sec3.paramT (N : ℝ) := Real.one_le_rpow hN_ge_one (by norm_num)
  have hQ0_ge1 : 1 ≤ P.Q₀ (N : ℝ) :=
    Real.one_le_rpow hT_ge1 (div_nonneg (sub_nonneg.mpr P.Θ₁_lt_delta.le) (by norm_num))
  have ⟨hK1, h2K⟩ := hK N (le_trans (le_max_right _ _) hN)
  have hK0_pos : 0 < P.K₀ (N : ℝ) := by linarith
  have hK_le : P.K₀ (N : ℝ) ≤ P.T₂ (N : ℝ) ^ (1 / 10 : ℝ) := by linarith
  have hAt5_xy := ((hmain N (le_trans (le_max_left _ _) hN)).2
    (P.K₀ (N : ℝ)) hK1 hK_le x y hx hy).1
  have hFw : descartesForm w = 0 := swapCoord_descartesForm_zero hv₀.1 j
  have hprimw : IsPrimitiveQuadruple w := swapCoord_isPrimitive hv₀.2.1 j
  have hTb_le : Sec3.paramT (N : ℝ) ^ b_exp ≤ Sec3.paramT (N : ℝ) ^ P.Θ₁ :=
    Real.rpow_le_rpow_of_exponent_le hT_ge1 hb_le
  let F := Sec3.familyPairs w P (N : ℝ)
  let fZ : Gamma × Gamma → ℤ := fun p => (Sec5b.tag w p).eval (2 * x) y
  let f : Gamma × Gamma → ℝ := fun p => (fZ p : ℝ)
  let a_sc : ℝ := (N : ℝ) / P.K₀ (N : ℝ)
  let R : ℝ := P.K₀ (N : ℝ) / (N : ℝ)
  have ha_pos : 0 < a_sc := div_pos hN_pos hK0_pos
  have hR_pos : 0 < R := div_pos hK0_pos hN_pos
  have ha_inv : a_sc⁻¹ = R := inv_div (N : ℝ) (P.K₀ (N : ℝ))
  let rep : (d : ℕ) → (hd : 1 ≤ d) → (Fin 4 → ZMod d) → Gamma := fun d hd z =>
    if hz : z ∈ orbitModFinset w d hd then
      Classical.choose ((mem_orbitModFinset_iff w d hd z).mp hz)
    else 1
  have hrep_spec : ∀ (d : ℕ) (hd : 1 ≤ d) (z : Fin 4 → ZMod d),
      z ∈ orbitModFinset w d hd → orbitMap w d (rep d hd z) = z := by
    intro d hd z hz
    dsimp only [rep]
    simp only [hz, ↓reduceDIte]
    exact Classical.choose_spec ((mem_orbitModFinset_iff w d hd z).mp hz)
  let M_int : ℝ → ℂ := fun β =>
    (Sec3.hatFn (a_sc * β) : ℂ) * eChar (-(β * (n : ℝ))) *
      ∑ q ∈ Finset.Ico 1 ⌈P.Q₀ (N : ℝ)⌉₊, ∑ d ∈ q.divisors,
        if hd : 1 ≤ d then
          ((d : ℤ) * (ArithmeticFunction.moebius (q / d) : ℤ) : ℂ) *
            ∑ z ∈ orbitSlice w (wVec x y) n d hd,
              ∑ p ∈ F, if (rep d hd z)⁻¹ * (p.1 * p.2) ∈ stabMod w d then eChar (β * f p) else 0
        else 0
  let A_int : ℝ → ℂ := fun β =>
    (Sec3.hatFn (a_sc * β) : ℂ) * eChar (-(β * (n : ℝ))) *
      ∑ q ∈ Finset.Ico 1 ⌈P.Q₀ (N : ℝ)⌉₊, ∑ d ∈ q.divisors,
        if hd : 1 ≤ d then
          ((d : ℤ) * (ArithmeticFunction.moebius (q / d) : ℤ) : ℂ) *
            ∑ _z ∈ orbitSlice w (wVec x y) n d hd,
              (∑ p ∈ F, eChar (β * f p)) / ((stabMod w d).index : ℂ)
        else 0
  have hM_eq : majorTermXY w P (N : ℝ) x y n = ∫ β in (-R)..R, M_int β := by
    unfold majorTermXY
    have hstep1 :
        (∑ q ∈ Finset.Ico 1 ⌈P.Q₀ (N : ℝ)⌉₊, ∑ r ∈ Finset.range q with Nat.Coprime r q,
          ∑ p ∈ F,
            eqChar q ((r : ℤ) * (stdInner (wVec x y) (vGamma w (p.1 * p.2)) - n)) *
              ∫ β : ℝ, (Sec3.hatFn (a_sc * β) : ℂ) * eChar (β * ((fZ p - n : ℤ) : ℝ))) =
        ∫ β in (-R)..R,
          ∑ q ∈ Finset.Ico 1 ⌈P.Q₀ (N : ℝ)⌉₊, ∑ r ∈ Finset.range q with Nat.Coprime r q,
            ∑ p ∈ F,
              eqChar q ((r : ℤ) * (fZ p - n)) *
                ((Sec3.hatFn (a_sc * β) : ℂ) * eChar (β * ((fZ p - n : ℤ) : ℝ))) := by
      have hterm_cont : ∀ (q r : ℕ) (p : Gamma × Gamma),
          Continuous (fun β : ℝ => eqChar q ((r : ℤ) * (fZ p - n)) *
            ((Sec3.hatFn (a_sc * β) : ℂ) * eChar (β * ((fZ p - n : ℤ) : ℝ)))) := fun q r p =>
        continuous_const.mul ((Complex.continuous_ofReal.comp
          (continuous_hatFn.comp (continuous_const.mul continuous_id))).mul
          (continuous_eChar.comp (continuous_id.mul continuous_const)))
      rw [intervalIntegral_finset_sum_complex_ab (Finset.Ico 1 ⌈P.Q₀ (N : ℝ)⌉₊) (-R) R
        (fun q β => ∑ r ∈ Finset.range q with Nat.Coprime r q, ∑ p ∈ F,
          eqChar q ((r : ℤ) * (fZ p - n)) *
            ((Sec3.hatFn (a_sc * β) : ℂ) * eChar (β * ((fZ p - n : ℤ) : ℝ))))
        (fun q _ => continuous_finset_sum_complex _ _ fun r _ =>
          continuous_finset_sum_complex _ _ fun p _ => hterm_cont q r p)]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [intervalIntegral_finset_sum_complex_ab ((Finset.range q).filter fun r => Nat.Coprime r q)
        (-R) R
        (fun r β => ∑ p ∈ F, eqChar q ((r : ℤ) * (fZ p - n)) *
          ((Sec3.hatFn (a_sc * β) : ℂ) * eChar (β * ((fZ p - n : ℤ) : ℝ))))
        (fun r _ => continuous_finset_sum_complex _ _ fun p _ => hterm_cont q r p)]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [intervalIntegral_finset_sum_complex_ab F (-R) R
        (fun p β => eqChar q ((r : ℤ) * (fZ p - n)) *
          ((Sec3.hatFn (a_sc * β) : ℂ) * eChar (β * ((fZ p - n : ℤ) : ℝ))))
        (fun p _ => hterm_cont q r p)]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [stdInner_wVec_eq_frakFGamma hFw (p.1 * p.2) x y,
        integral_hatFn_eChar_eq_intervalIntegral ha_pos, ha_inv,
        intervalIntegral.integral_const_mul]
      rfl
    rw [hstep1]
    refine intervalIntegral.integral_congr fun β _ => ?_
    dsimp only [M_int]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq1 : 1 ≤ q := (Finset.mem_Ico.mp hq).1
    have he_split : ∀ p : Gamma × Gamma,
        eChar (β * ((fZ p - n : ℤ) : ℝ)) = eChar (-(β * (n : ℝ))) * eChar (β * f p) := by
      intro p
      rw [← eChar_add]
      congr 1; dsimp only [f]; push_cast; ring
    calc ∑ r ∈ Finset.range q with Nat.Coprime r q,
          ∑ p ∈ F, eqChar q ((r : ℤ) * (fZ p - n)) *
            ((Sec3.hatFn (a_sc * β) : ℂ) * eChar (β * ((fZ p - n : ℤ) : ℝ)))
        = ∑ p ∈ F, ∑ r ∈ Finset.range q with Nat.Coprime r q,
            eqChar q ((r : ℤ) * (fZ p - n)) *
              ((Sec3.hatFn (a_sc * β) : ℂ) * eChar (-(β * (n : ℝ))) * eChar (β * f p)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => ?_
          rw [he_split p]; ring
      _ = (Sec3.hatFn (a_sc * β) : ℂ) * eChar (-(β * (n : ℝ))) *
            ∑ p ∈ F, (cRam q (fZ p - n) : ℂ) * eChar (β * f p) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [← Finset.sum_mul, ← cRam_eq_sum_eqChar q hq1 (fZ p - n)]
          ring
      _ = (Sec3.hatFn (a_sc * β) : ℂ) * eChar (-(β * (n : ℝ))) *
            ∑ d ∈ q.divisors,
              if hd : 1 ≤ d then
                ((d : ℤ) * (ArithmeticFunction.moebius (q / d) : ℤ) : ℂ) *
                  ∑ p ∈ F, if (d : ℤ) ∣ (fZ p - n) then eChar (β * f p) else 0
              else 0 := by
          congr 1
          have hram : ∀ p ∈ F,
              (cRam q (fZ p - n) : ℂ) * eChar (β * f p) =
                ∑ d ∈ q.divisors,
                  if hd : 1 ≤ d then
                    ((d : ℤ) * (ArithmeticFunction.moebius (q / d) : ℤ) : ℂ) *
                      (if (d : ℤ) ∣ (fZ p - n) then eChar (β * f p) else 0)
                  else 0 := by
            intro p _
            rw [cRam_eq_sum_divisors_ite q hq1, Int.cast_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun d hd_mem => ?_
            have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd_mem
            simp only [hd1, ↓reduceDIte]
            split_ifs <;> simp
          rw [Finset.sum_congr rfl hram, Finset.sum_comm]
          refine Finset.sum_congr rfl fun d hd_mem => ?_
          have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd_mem
          simp only [hd1, ↓reduceDIte, Finset.mul_sum]
      _ = (Sec3.hatFn (a_sc * β) : ℂ) * eChar (-(β * (n : ℝ))) *
            ∑ d ∈ q.divisors,
              if hd : 1 ≤ d then
                ((d : ℤ) * (ArithmeticFunction.moebius (q / d) : ℤ) : ℂ) *
                  ∑ z ∈ orbitSlice w (wVec x y) n d hd,
                    ∑ p ∈ F,
                      if (rep d hd z)⁻¹ * (p.1 * p.2) ∈ stabMod w d then eChar (β * f p) else 0
              else 0 := by
          congr 1
          refine Finset.sum_congr rfl fun d hd_mem => ?_
          have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd_mem
          simp only [hd1, ↓reduceDIte]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => ?_
          have hinner_z : ∀ z ∈ orbitSlice w (wVec x y) n d hd1,
              (if (rep d hd1 z)⁻¹ * (p.1 * p.2) ∈ stabMod w d then eChar (β * f p) else 0) =
                (if z = orbitMap w d (p.1 * p.2) then eChar (β * f p) else 0) := by
            intro z hz
            have hz_orb : z ∈ orbitModFinset w d hd1 := (Finset.mem_filter.mp hz).1
            have hiff : (rep d hd1 z)⁻¹ * (p.1 * p.2) ∈ stabMod w d ↔
                z = orbitMap w d (p.1 * p.2) := by
              rw [← orbitMap_eq_iff_inv_mul_mem_stabMod, hrep_spec d hd1 z hz_orb, eq_comm]
            simp only [hiff]
          rw [Finset.sum_congr rfl hinner_z, Finset.sum_ite_eq']
          have hdvd_iff : (d : ℤ) ∣ (fZ p - n) ↔
              orbitMap w d (p.1 * p.2) ∈ orbitSlice w (wVec x y) n d hd1 := by
            let : NeZero d := ⟨Nat.one_le_iff_ne_zero.mp hd1⟩
            dsimp only [orbitSlice]
            rw [Finset.mem_filter,
              and_iff_right ((mem_orbitModFinset_iff w d hd1 _).mpr ⟨p.1 * p.2, rfl⟩),
              ← sub_eq_zero, nc_inner_orbitMap_eq_cast,
              stdInner_wVec_eq_frakFGamma hFw (p.1 * p.2) x y, ZMod.intCast_zmod_eq_zero_iff_dvd]
            exact Iff.rfl
          simp only [hdvd_iff]
  have hA_eq :
      ((partialSingularSeries w (wVec x y) (P.Q₀ (N : ℝ)) n *
        archimedeanFactor w P (N : ℝ) x y n : ℝ) : ℂ) =
      ∫ β in (-R)..R, A_int β := by
    have harch : ((archimedeanFactor w P (N : ℝ) x y n : ℝ) : ℂ) =
        ∫ β in (-R)..R,
          (Sec3.hatFn (a_sc * β) : ℂ) * eChar (-(β * (n : ℝ))) * ∑ p ∈ F, eChar (β * f p) := by
      unfold archimedeanFactor
      push_cast
      rw [Finset.mul_sum]
      have hterm : ∀ p ∈ F,
          ((P.K₀ (N : ℝ) : ℂ) / (N : ℂ)) *
            (Sec3.hatFnFT (((f p - (n : ℝ)) : ℝ) * (P.K₀ (N : ℝ) / (N : ℝ))) : ℂ) =
          ∫ β in (-R)..R,
            (Sec3.hatFn (a_sc * β) : ℂ) * eChar (-(β * (n : ℝ))) * eChar (β * f p) := by
        intro p _
        have h1 := integral_hatFn_mul_eChar ha_pos ((fZ p - n : ℤ) : ℝ)
        rw [integral_hatFn_eChar_eq_intervalIntegral ha_pos, ha_inv] at h1
        have harg : ((fZ p - n : ℤ) : ℝ) / a_sc =
            (f p - (n : ℝ)) * (P.K₀ (N : ℝ) / (N : ℝ)) := by
          dsimp only [a_sc, f]; push_cast; field_simp [hN_pos.ne', hK0_pos.ne']
        rw [harg] at h1
        have hleft : (((R * Sec3.hatFnFT ((f p - (n : ℝ)) * (P.K₀ (N : ℝ) / (N : ℝ))) : ℝ) : ℂ)) =
            ((P.K₀ (N : ℝ) : ℂ) / (N : ℂ)) *
              (Sec3.hatFnFT ((f p - (n : ℝ)) * (P.K₀ (N : ℝ) / (N : ℝ))) : ℂ) := by
          dsimp only [R]; push_cast; rfl
        rw [← hleft, ← h1]
        refine intervalIntegral.integral_congr fun β _ => ?_
        have he : eChar (β * ((fZ p - n : ℤ) : ℝ)) =
            eChar (-(β * (n : ℝ))) * eChar (β * f p) := by
          rw [← eChar_add]; congr 1; dsimp only [f]; push_cast; ring
        rw [he]; ring
      rw [Finset.sum_congr rfl hterm]
      rw [← intervalIntegral_finset_sum_complex_ab F (-R) R
        (fun p β => (Sec3.hatFn (a_sc * β) : ℂ) * eChar (-(β * (n : ℝ))) * eChar (β * f p))
        (fun p _ =>
          ((Complex.continuous_ofReal.comp
            (continuous_hatFn.comp (continuous_const.mul continuous_id))).mul
            (continuous_eChar.comp (continuous_id.mul continuous_const).neg)).mul
            (continuous_eChar.comp (continuous_id.mul continuous_const)))]
      refine intervalIntegral.integral_congr fun β _ => ?_
      rw [Finset.mul_sum]
    rw [Complex.ofReal_mul, harch, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun β _ => ?_
    dsimp only [A_int]
    unfold partialSingularSeries
    push_cast
    have hloc : ∀ q ∈ Finset.Ico 1 ⌈P.Q₀ (N : ℝ)⌉₊,
        (localTerm w (wVec x y) n q : ℂ) =
          ∑ d ∈ q.divisors,
            if hd : 1 ≤ d then
              ((d : ℤ) * (ArithmeticFunction.moebius (q / d) : ℤ) : ℂ) *
                ((orbitSlice w (wVec x y) n d hd).card : ℂ) / ((stabMod w d).index : ℂ)
            else 0 := by
      intro q hq
      have hq1 : 1 ≤ q := (Finset.mem_Ico.mp hq).1
      rw [localTerm_eq_sum_divisors_slice w (wVec x y) n q hq1, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun d hd_mem => ?_
      have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd_mem
      simp only [hd1, ↓reduceDIte]
      rw [card_orbitModFinset_eq_index w d hd1]
      push_cast; ring
    rw [Finset.sum_congr rfl hloc]
    calc (∑ q ∈ Finset.Ico 1 ⌈P.Q₀ (N : ℝ)⌉₊, ∑ d ∈ q.divisors,
            if hd : 1 ≤ d then
              ((d : ℤ) * (ArithmeticFunction.moebius (q / d) : ℤ) : ℂ) *
                ((orbitSlice w (wVec x y) n d hd).card : ℂ) / ((stabMod w d).index : ℂ)
            else 0) *
          ((Sec3.hatFn (a_sc * β) : ℂ) * eChar (-(β * (n : ℝ))) * ∑ p ∈ F, eChar (β * f p))
        = (Sec3.hatFn (a_sc * β) : ℂ) * eChar (-(β * (n : ℝ))) *
            ((∑ q ∈ Finset.Ico 1 ⌈P.Q₀ (N : ℝ)⌉₊, ∑ d ∈ q.divisors,
              if hd : 1 ≤ d then
                ((d : ℤ) * (ArithmeticFunction.moebius (q / d) : ℤ) : ℂ) *
                  ((orbitSlice w (wVec x y) n d hd).card : ℂ) / ((stabMod w d).index : ℂ)
              else 0) * ∑ p ∈ F, eChar (β * f p)) := by ring
      _ = (Sec3.hatFn (a_sc * β) : ℂ) * eChar (-(β * (n : ℝ))) *
            ∑ q ∈ Finset.Ico 1 ⌈P.Q₀ (N : ℝ)⌉₊, ∑ d ∈ q.divisors,
              if hd : 1 ≤ d then
                ((d : ℤ) * (ArithmeticFunction.moebius (q / d) : ℤ) : ℂ) *
                  ∑ _z ∈ orbitSlice w (wVec x y) n d hd,
                    (∑ p ∈ F, eChar (β * f p)) / ((stabMod w d).index : ℂ)
              else 0 := by
          congr 1
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun d hd_mem => ?_
          have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd_mem
          simp only [hd1, ↓reduceDIte, Finset.sum_const, nsmul_eq_mul]
          ring
  have hM_cont : Continuous M_int := by
    refine ((Complex.continuous_ofReal.comp
      (continuous_hatFn.comp (continuous_const.mul continuous_id))).mul
      (continuous_eChar.comp (continuous_id.mul continuous_const).neg)).mul
      (continuous_finset_sum_complex _ _ fun q _ =>
        continuous_finset_sum_complex _ _ fun d _ => ?_)
    split_ifs
    · exact continuous_const.mul (continuous_finset_sum_complex _ _ fun z _ =>
        continuous_finset_sum_complex _ _ fun p _ => by
          split_ifs
          · exact continuous_eChar.comp (continuous_id.mul continuous_const)
          · exact continuous_const)
    · exact continuous_const
  have hA_cont : Continuous A_int := by
    refine ((Complex.continuous_ofReal.comp
      (continuous_hatFn.comp (continuous_const.mul continuous_id))).mul
      (continuous_eChar.comp (continuous_id.mul continuous_const).neg)).mul
      (continuous_finset_sum_complex _ _ fun q _ =>
        continuous_finset_sum_complex _ _ fun d _ => ?_)
    split_ifs
    · exact continuous_const.mul (continuous_finset_sum_complex _ _ fun z _ =>
        (continuous_finset_sum_complex _ _ fun p _ =>
          continuous_eChar.comp (continuous_id.mul continuous_const)).div_const _)
    · exact continuous_const
  have hdiff_eq :
      majorTermXY w P (N : ℝ) x y n -
        ((partialSingularSeries w (wVec x y) (P.Q₀ (N : ℝ)) n *
          archimedeanFactor w P (N : ℝ) x y n : ℝ) : ℂ) =
      ∫ β in (-R)..R, (M_int β - A_int β) := by
    rw [hM_eq, hA_eq, intervalIntegral.integral_sub (hM_cont.intervalIntegrable _ _)
      (hA_cont.intervalIntegrable _ _)]
  rw [hdiff_eq]
  let C_bd : ℝ := 128 * P.Q₀ (N : ℝ) ^ 4 * (B₁ * Sec3.paramT (N : ℝ) ^ P.Θ₁ * P.K₀ (N : ℝ))
  have hC_nonneg : 0 ≤ C_bd := by positivity
  have hpoint : ∀ β ∈ Set.uIoc (-R) R, ‖M_int β - A_int β‖ ≤ C_bd := by
    intro β _
    by_cases hβ : |β| < R
    · have hdiff_pt : M_int β - A_int β =
          (Sec3.hatFn (a_sc * β) : ℂ) * eChar (-(β * (n : ℝ))) *
            ∑ q ∈ Finset.Ico 1 ⌈P.Q₀ (N : ℝ)⌉₊, ∑ d ∈ q.divisors,
              if hd : 1 ≤ d then
                ((d : ℤ) * (ArithmeticFunction.moebius (q / d) : ℤ) : ℂ) *
                  ∑ z ∈ orbitSlice w (wVec x y) n d hd,
                    ((∑ p ∈ F, if (rep d hd z)⁻¹ * (p.1 * p.2) ∈ stabMod w d then
                        eChar (β * f p) else 0) -
                      (∑ p ∈ F, eChar (β * f p)) / ((stabMod w d).index : ℂ))
              else 0 := by
        dsimp only [M_int, A_int]
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun d hd_mem => ?_
        have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd_mem
        simp only [hd1, ↓reduceDIte, ← mul_sub, ← Finset.sum_sub_distrib]
      rw [hdiff_pt, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hatFn_nonneg _), norm_eChar, mul_one]
      have hsum_le :
          ‖∑ q ∈ Finset.Ico 1 ⌈P.Q₀ (N : ℝ)⌉₊, ∑ d ∈ q.divisors,
            if hd : 1 ≤ d then
              ((d : ℤ) * (ArithmeticFunction.moebius (q / d) : ℤ) : ℂ) *
                ∑ z ∈ orbitSlice w (wVec x y) n d hd,
                  ((∑ p ∈ F, if (rep d hd z)⁻¹ * (p.1 * p.2) ∈ stabMod w d then
                      eChar (β * f p) else 0) -
                    (∑ p ∈ F, eChar (β * f p)) / ((stabMod w d).index : ℂ))
            else 0‖ ≤ C_bd := by
        calc ‖∑ q ∈ Finset.Ico 1 ⌈P.Q₀ (N : ℝ)⌉₊, ∑ d ∈ q.divisors,
              if hd : 1 ≤ d then
                ((d : ℤ) * (ArithmeticFunction.moebius (q / d) : ℤ) : ℂ) *
                  ∑ z ∈ orbitSlice w (wVec x y) n d hd,
                    ((∑ p ∈ F, if (rep d hd z)⁻¹ * (p.1 * p.2) ∈ stabMod w d then
                        eChar (β * f p) else 0) -
                      (∑ p ∈ F, eChar (β * f p)) / ((stabMod w d).index : ℂ))
              else 0‖
            ≤ ∑ q ∈ Finset.Ico 1 ⌈P.Q₀ (N : ℝ)⌉₊, ∑ d ∈ q.divisors,
                if hd : 1 ≤ d then
                  ((d : ℝ) * ((orbitSlice w (wVec x y) n d hd).card : ℝ)) *
                    (B₁ * Sec3.paramT (N : ℝ) ^ P.Θ₁ * P.K₀ (N : ℝ))
                else 0 := by
              refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun q _ => ?_)
              refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun d hd_mem => ?_)
              have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd_mem
              simp only [hd1, ↓reduceDIte]
              rw [norm_mul]
              have hcoeff_le : ‖((d : ℤ) * (ArithmeticFunction.moebius (q / d) : ℤ) : ℂ)‖ ≤ (d : ℝ) := by
                rw [norm_mul, Complex.norm_intCast, Complex.norm_intCast,
                  show ((d : ℤ) : ℝ) = (d : ℝ) by norm_cast, abs_of_nonneg (Nat.cast_nonneg _)]
                have hmu := abs_moebius_le_one (q / d)
                nlinarith [Nat.cast_nonneg (α := ℝ) d]
              have hinner_le :
                  ‖∑ z ∈ orbitSlice w (wVec x y) n d hd1,
                    ((∑ p ∈ F, if (rep d hd1 z)⁻¹ * (p.1 * p.2) ∈ stabMod w d then
                        eChar (β * f p) else 0) -
                      (∑ p ∈ F, eChar (β * f p)) / ((stabMod w d).index : ℂ))‖ ≤
                  ((orbitSlice w (wVec x y) n d hd1).card : ℝ) *
                    (B₁ * Sec3.paramT (N : ℝ) ^ P.Θ₁ * P.K₀ (N : ℝ)) := by
                calc ‖∑ z ∈ orbitSlice w (wVec x y) n d hd1, _‖
                    ≤ ∑ z ∈ orbitSlice w (wVec x y) n d hd1,
                        (B₁ * Sec3.paramT (N : ℝ) ^ P.Θ₁ * P.K₀ (N : ℝ)) := by
                      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun z _ => ?_)
                      have h5 := hAt5_xy β hβ d hd1 (stabMod w d) (GammaCong_le_stabMod w d) (rep d hd1 z)
                      exact le_trans h5
                        (mul_le_mul_of_nonneg_right
                          (mul_le_mul_of_nonneg_left hTb_le hB₁.le) hK0_pos.le)
                  _ = ((orbitSlice w (wVec x y) n d hd1).card : ℝ) *
                        (B₁ * Sec3.paramT (N : ℝ) ^ P.Θ₁ * P.K₀ (N : ℝ)) := by simp
              calc ‖((d : ℤ) * (ArithmeticFunction.moebius (q / d) : ℤ) : ℂ)‖ *
                    ‖∑ z ∈ orbitSlice w (wVec x y) n d hd1, _‖
                  ≤ (d : ℝ) * (((orbitSlice w (wVec x y) n d hd1).card : ℝ) *
                      (B₁ * Sec3.paramT (N : ℝ) ^ P.Θ₁ * P.K₀ (N : ℝ))) :=
                    mul_le_mul hcoeff_le hinner_le (norm_nonneg _) (Nat.cast_nonneg _)
                _ = ((d : ℝ) * ((orbitSlice w (wVec x y) n d hd1).card : ℝ)) *
                      (B₁ * Sec3.paramT (N : ℝ) ^ P.Θ₁ * P.K₀ (N : ℝ)) := by ring
          _ = (∑ q ∈ Finset.Ico 1 ⌈P.Q₀ (N : ℝ)⌉₊, ∑ d ∈ q.divisors,
                if hd : 1 ≤ d then (d : ℝ) * ((orbitSlice w (wVec x y) n d hd).card : ℝ) else 0) *
              (B₁ * Sec3.paramT (N : ℝ) ^ P.Θ₁ * P.K₀ (N : ℝ)) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun q _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun d _ => by split_ifs <;> ring
          _ ≤ (128 * P.Q₀ (N : ℝ) ^ 4) * (B₁ * Sec3.paramT (N : ℝ) ^ P.Θ₁ * P.K₀ (N : ℝ)) :=
              mul_le_mul_of_nonneg_right
                (sum_d_mul_orbitSlice_le w hFw hprimw x y n hQ0_ge1) (by positivity)
      calc Sec3.hatFn (a_sc * β) * ‖∑ q ∈ Finset.Ico 1 ⌈P.Q₀ (N : ℝ)⌉₊, _‖
          ≤ 1 * C_bd := mul_le_mul (hatFn_le_one _) hsum_le (norm_nonneg _) zero_le_one
        _ = C_bd := one_mul _
    · push Not at hβ
      have habs : 1 ≤ |a_sc * β| := by
        rw [abs_mul, abs_of_pos ha_pos]
        have hmul := mul_le_mul_of_nonneg_left hβ ha_pos.le
        rwa [show a_sc * R = 1 by dsimp only [a_sc, R]; field_simp [hN_pos.ne', hK0_pos.ne']] at hmul
      have h0 : Sec3.hatFn (a_sc * β) = 0 := hatFn_eq_zero_of_one_le_abs habs
      have hMA0 : M_int β - A_int β = 0 := by
        dsimp only [M_int, A_int]
        rw [h0]; simp
      rw [hMA0, norm_zero]
      exact hC_nonneg
  calc ‖∫ β in (-R)..R, (M_int β - A_int β)‖
      ≤ C_bd * |R - (-R)| := intervalIntegral.norm_integral_le_of_norm_le_const hpoint
    _ = C_bd * (2 * R) := by rw [sub_neg_eq_add, abs_of_pos (by linarith)]; ring
    _ = (256 * B₁) * (Sec3.paramT (N : ℝ) ^ P.Θ₁ / (N : ℝ)) * P.K₀ (N : ℝ) ^ 2 * P.Q₀ (N : ℝ) ^ 4 := by
        dsimp only [C_bd, R]; ring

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
  intro w
  let D : ℝ := PaperLib.Nat.divisorRpowBoundConst ε
  have hD_pos : 0 < D := PaperLib.Nat.divisorRpowBoundConst_pos hε
  refine ⟨2 / D, 30 * D, by positivity, by positivity, fun N n hband hadm => ?_⟩
  have hFw : descartesForm w = 0 := swapCoord_descartesForm_zero hv₀.1 j
  have hprimw : IsPrimitiveQuadruple w := swapCoord_isPrimitive hv₀.2.1 j
  have hn_pos_R : (0 : ℝ) < (n : ℝ) := lt_of_le_of_lt (by positivity) hband.1
  have hn_pos : (0 : ℤ) < n := by exact_mod_cast hn_pos_R
  have hn_ne : n ≠ 0 := hn_pos.ne'
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have hlt : (n : ℝ) < (N : ℝ) := by exact_mod_cast hband.2
    linarith
  have hnatAbs_eq : (n.natAbs : ℝ) = (n : ℝ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hn_pos.le]
  have hnatAbs_le : (n.natAbs : ℝ) ≤ (N : ℝ) := by
    rw [hnatAbs_eq]
    exact_mod_cast hband.2.le
  have hdiv_le : (n.natAbs.divisors.card : ℝ) ≤ D * (N : ℝ) ^ ε := by
    calc (n.natAbs.divisors.card : ℝ)
        ≤ D * (n.natAbs : ℝ) ^ ε :=
          PaperLib.Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow hε n.natAbs
      _ ≤ D * (N : ℝ) ^ ε :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (Nat.cast_nonneg _) hnatAbs_le hε.le) hD_pos.le
  have hdiv_pos : (0 : ℝ) < (n.natAbs.divisors.card : ℝ) := by
    have h1 : 1 ∈ n.natAbs.divisors := Nat.mem_divisors.mpr ⟨one_dvd _, Int.natAbs_ne_zero.mpr hn_ne⟩
    exact_mod_cast Finset.card_pos.mpr ⟨1, h1⟩
  have hbounds := singularSeries_divisor_bounds w hFw hprimw hn_ne hadm
  constructor
  · calc (2 / D) * (N : ℝ) ^ (-ε)
        = 2 / (D * (N : ℝ) ^ ε) := by
          rw [Real.rpow_neg hN_pos.le]
          ring
      _ ≤ 2 / (n.natAbs.divisors.card : ℝ) :=
          div_le_div_of_nonneg_left (by norm_num) hdiv_pos hdiv_le
      _ ≤ singularSeries w n := hbounds.1
  · calc singularSeries w n
        ≤ 30 * (n.natAbs.divisors.card : ℝ) := hbounds.2
      _ ≤ 30 * (D * (N : ℝ) ^ ε) := mul_le_mul_of_nonneg_left hdiv_le (by norm_num)
      _ = (30 * D) * (N : ℝ) ^ ε := by ring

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
  by_cases hy0 : y = 0
  · subst hy0; rw [Sec3.hatFnFT_zero]; norm_num
  · unfold Sec3.hatFnFT
    simp only [hy0, ↓reduceIte]
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
    have habs_pos : 0 < |y| := abs_pos.mpr hy0
    have hx_pos : 0 < Real.pi * |y| := mul_pos hpi_pos habs_pos
    have hx_le : Real.pi * |y| ≤ Real.pi / 2 := by nlinarith
    have hsin : 2 / Real.pi * (Real.pi * |y|) ≤ Real.sin (Real.pi * |y|) :=
      Real.mul_le_sin hx_pos.le hx_le
    have hdiv : 2 / Real.pi ≤ Real.sin (Real.pi * |y|) / (Real.pi * |y|) :=
      (le_div_iff₀ hx_pos).mpr hsin
    have heq : (Real.sin (Real.pi * y) / (Real.pi * y)) ^ 2 =
        (Real.sin (Real.pi * |y|) / (Real.pi * |y|)) ^ 2 := by
      rcases le_or_gt 0 y with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, mul_neg, Real.sin_neg, neg_div_neg_eq]
    rw [heq]
    have hsq : (2 / Real.pi) ^ 2 ≤ (Real.sin (Real.pi * |y|) / (Real.pi * |y|)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hdiv 2
    have hnum : (2 : ℝ) / 5 < (2 / Real.pi) ^ 2 := by
      rw [div_pow, lt_div_iff₀ (sq_pos_of_pos hpi_pos)]
      nlinarith
    exact lt_of_lt_of_le hnum hsq

/-- Paper: §6, Proof of Theorem 6.2, p. 39.
Uniform discrete Fejér sum bound: for every scale $H \ge 1$, every center $a \in \mathbb{Z}$,
and every finite set $S \subset \mathbb{Z}$,
$\sum_{n \in S} \frac{1}{H} \widehat{\mathfrak{t}}((a - n) / H) \le 7$. -/
theorem sum_hatFnFT_le {H : ℝ} (hH : 1 ≤ H) (a : ℤ) (S : Finset ℤ) :
    ∑ n ∈ S, (1 / H) * Sec3.hatFnFT (((a - n : ℤ) : ℝ) / H) ≤ 7 := by
  have hH_pos : 0 < H := by linarith
  let T : Finset ℤ := S.image (fun n => a - n)
  have hrew : ∑ n ∈ S, (1 / H) * Sec3.hatFnFT (((a - n : ℤ) : ℝ) / H) =
      ∑ m ∈ T, (1 / H) * Sec3.hatFnFT ((m : ℝ) / H) := by
    symm
    exact Finset.sum_image (f := fun m : ℤ => (1 / H) * Sec3.hatFnFT ((m : ℝ) / H))
      (fun x _ y _ hxy => by omega)
  rw [hrew]
  let M : ℕ := ⌊H⌋₊
  have hM1 : 1 ≤ M := Nat.le_floor (by exact_mod_cast hH)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hM_le : (M : ℝ) ≤ H := Nat.floor_le hH_pos.le
  have hH_lt : H < (M : ℝ) + 1 := Nat.lt_floor_add_one H
  let T₁ : Finset ℤ := T.filter (fun m => m.natAbs ≤ M)
  let T₂ : Finset ℤ := T.filter (fun m => ¬ m.natAbs ≤ M)
  rw [← Finset.sum_filter_add_sum_filter_not T (fun m => m.natAbs ≤ M)]
  have h1 : ∑ m ∈ T₁, (1 / H) * Sec3.hatFnFT ((m : ℝ) / H) ≤ 3 := by
    have hsub : T₁ ⊆ Finset.Icc (-(M : ℤ)) (M : ℤ) := by
      intro m hm
      have habs : m.natAbs ≤ M := (Finset.mem_filter.mp hm).2
      rw [Finset.mem_Icc]
      omega
    calc ∑ m ∈ T₁, (1 / H) * Sec3.hatFnFT ((m : ℝ) / H)
        ≤ ∑ _m ∈ T₁, (1 / H) :=
          Finset.sum_le_sum fun m _ => by
            have := hatFnFT_le_one ((m : ℝ) / H)
            have h0 : 0 ≤ 1 / H := by positivity
            nlinarith
      _ = (T₁.card : ℝ) * (1 / H) := by simp
      _ ≤ ((Finset.Icc (-(M : ℤ)) (M : ℤ)).card : ℝ) * (1 / H) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (by positivity)
      _ = (2 * (M : ℝ) + 1) / H := by
          rw [Int.card_Icc]
          have htoNat : ((M : ℤ) + 1 - -(M : ℤ)).toNat = 2 * M + 1 := by omega
          rw [htoNat]
          push_cast; ring
      _ ≤ (2 * H + 1) / H := div_le_div_of_nonneg_right (by linarith) hH_pos.le
      _ ≤ 3 := by rw [div_le_iff₀ hH_pos]; linarith
  have h2 : ∑ m ∈ T₂, (1 / H) * Sec3.hatFnFT ((m : ℝ) / H) ≤ 4 / 9 := by
    let R : ℕ := T₂.sup Int.natAbs
    have hterm : ∀ m ∈ T₂,
        (1 / H) * Sec3.hatFnFT ((m : ℝ) / H) ≤ (H / 9) * (1 / (m.natAbs : ℝ) ^ 2) := by
      intro m hm
      have hgt : M < m.natAbs := Nat.lt_of_not_le (Finset.mem_filter.mp hm).2
      have hm_ne : (m : ℝ) ≠ 0 := by
        intro h0
        have : m = 0 := by exact_mod_cast h0
        subst this; simp at hgt
      have hdiv_ne : (m : ℝ) / H ≠ 0 := div_ne_zero hm_ne hH_pos.ne'
      have hbd := hatFnFT_le_inv_nine_mul_sq hdiv_ne
      have hsq : ((m : ℝ)) ^ 2 = (m.natAbs : ℝ) ^ 2 := by
        rw [← Int.cast_pow, ← Int.natAbs_sq, Int.cast_pow, Int.cast_natCast]
      calc (1 / H) * Sec3.hatFnFT ((m : ℝ) / H)
          ≤ (1 / H) * (1 / (9 * ((m : ℝ) / H) ^ 2)) :=
            mul_le_mul_of_nonneg_left hbd (by positivity)
        _ = (H / 9) * (1 / (m.natAbs : ℝ) ^ 2) := by
            rw [div_pow, hsq]
            field_simp [hH_pos.ne']
    have hsplit2 : ∑ m ∈ T₂, (1 / (m.natAbs : ℝ) ^ 2) ≤ 2 / (M : ℝ) := by
      rw [← Finset.sum_filter_add_sum_filter_not T₂ (fun m => 0 ≤ m)]
      have hhalf : ∀ (A : Finset ℤ), A ⊆ T₂ → (∀ x ∈ A, ∀ y ∈ A, x.natAbs = y.natAbs → x = y) →
          ∑ m ∈ A, (1 : ℝ) / (m.natAbs : ℝ) ^ 2 ≤ 1 / (M : ℝ) := by
        intro A hAT hinj
        have himg : A.image Int.natAbs ⊆ Finset.Icc (M + 1) R := by
          intro j hj
          obtain ⟨m, hmA, rfl⟩ := Finset.mem_image.mp hj
          have hm2 := hAT hmA
          have hgt : M < m.natAbs := Nat.lt_of_not_le (Finset.mem_filter.mp hm2).2
          have hleR : m.natAbs ≤ R := Finset.le_sup (f := Int.natAbs) hm2
          exact Finset.mem_Icc.mpr ⟨by omega, hleR⟩
        calc ∑ m ∈ A, (1 : ℝ) / (m.natAbs : ℝ) ^ 2
            = ∑ j ∈ A.image Int.natAbs, (1 : ℝ) / (j : ℝ) ^ 2 :=
              (Finset.sum_image (f := fun j : ℕ => (1 : ℝ) / (j : ℝ) ^ 2)
                (fun x hx y hy h => hinj x hx y hy h)).symm
          _ ≤ ∑ j ∈ Finset.Icc (M + 1) R, (1 : ℝ) / (j : ℝ) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => by positivity)
          _ ≤ 1 / (((M + 1 : ℕ) : ℝ) - 1) := sum_inv_sq_Icc_le (M + 1) R (by omega)
          _ = 1 / (M : ℝ) := by push_cast; ring
      have hpos_sum := hhalf (T₂.filter (fun m => 0 ≤ m)) (Finset.filter_subset _ _) (by
        intro x hx y hy hxy
        have hx0 := (Finset.mem_filter.mp hx).2
        have hy0 := (Finset.mem_filter.mp hy).2
        omega)
      have hneg_sum := hhalf (T₂.filter (fun m => ¬ 0 ≤ m)) (Finset.filter_subset _ _) (by
        intro x hx y hy hxy
        have hx0 := (Finset.mem_filter.mp hx).2
        have hy0 := (Finset.mem_filter.mp hy).2
        omega)
      calc ∑ x ∈ T₂ with 0 ≤ x, (1 : ℝ) / (x.natAbs : ℝ) ^ 2 +
            ∑ x ∈ T₂ with ¬ 0 ≤ x, (1 : ℝ) / (x.natAbs : ℝ) ^ 2
          ≤ 1 / (M : ℝ) + 1 / (M : ℝ) := add_le_add hpos_sum hneg_sum
        _ = 2 / (M : ℝ) := by ring
    calc ∑ m ∈ T₂, (1 / H) * Sec3.hatFnFT ((m : ℝ) / H)
        ≤ ∑ m ∈ T₂, (H / 9) * (1 / (m.natAbs : ℝ) ^ 2) := Finset.sum_le_sum hterm
      _ = (H / 9) * ∑ m ∈ T₂, (1 / (m.natAbs : ℝ) ^ 2) := (Finset.mul_sum _ _ _).symm
      _ ≤ (H / 9) * (2 / (M : ℝ)) := mul_le_mul_of_nonneg_left hsplit2 (by positivity)
      _ ≤ 4 / 9 := by
          have hHM : H ≤ 2 * (M : ℝ) := by
            have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
            linarith
          rw [show (H / 9) * (2 / (M : ℝ)) = 2 * H / (9 * (M : ℝ)) by ring,
            div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 9)]
          linarith
  exact le_trans (add_le_add h1 h2) (by norm_num)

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
  intro w
  obtain ⟨a, b, d, _, _, _, hPeq, _, hAt5⟩ := hP
  have hd_le : d ≤ P.Θ₁ := by
    have hΘ : P.Θ₁ = max b d := by rw [hPeq]; rfl
    rw [hΘ]
    exact le_max_right b d
  obtain ⟨B₁, c₁, hB₁, hc₁, N₁, hN₁, hmain⟩ := hAt5 v₀ hv₀ j
  obtain ⟨N₂, hN₂, hK⟩ := two_mul_K0_le_T2_rpow P hgap
  refine ⟨c₁ / 5, 2 * B₁ / 5, by positivity, by positivity,
    max N₁ N₂, le_trans hN₂ (le_max_right _ _), fun N hN x y hx hy n hband => ?_⟩
  have hN_ge1 : 1 ≤ N := le_trans (le_trans hN₂ (le_max_right _ _)) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ge_one : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge1
  have hT_ge1 : 1 ≤ Sec3.paramT (N : ℝ) := Real.one_le_rpow hN_ge_one (by norm_num)
  have ⟨hK1, h2K⟩ := hK N (le_trans (le_max_right _ _) hN)
  have hK0_pos : 0 < P.K₀ (N : ℝ) := by linarith
  have h2K_gt1 : 1 < 2 * P.K₀ (N : ℝ) := by linarith
  have hcount := ((hmain N (le_trans (le_max_left _ _) hN)).2
    (2 * P.K₀ (N : ℝ)) h2K_gt1 h2K x y hx hy).2 n hband
  let F := Sec3.familyPairs w P (N : ℝ)
  let F' := F.filter (fun p => |((Sec5b.tag w p).eval (2 * x) y : ℝ) - (n : ℝ)| <
    (N : ℝ) / (2 * P.K₀ (N : ℝ)))
  have hF'_sum : (2 / 5 : ℝ) * (F'.card : ℝ) ≤
      ∑ p ∈ F, Sec3.hatFnFT ((((Sec5b.tag w p).eval (2 * x) y - n : ℤ) : ℝ) *
        (P.K₀ (N : ℝ) / (N : ℝ))) := by
    calc (2 / 5 : ℝ) * (F'.card : ℝ)
        = ∑ _p ∈ F', (2 / 5 : ℝ) := by simp [mul_comm]
      _ ≤ ∑ p ∈ F', Sec3.hatFnFT ((((Sec5b.tag w p).eval (2 * x) y - n : ℤ) : ℝ) *
            (P.K₀ (N : ℝ) / (N : ℝ))) := by
          refine Finset.sum_le_sum fun p hp => le_of_lt (hatFnFT_gt_two_fifths ?_)
          have hlt := (Finset.mem_filter.mp hp).2
          rw [Int.cast_sub, abs_mul, abs_of_pos (div_pos hK0_pos hN_pos)]
          have h1 : |((Sec5b.tag w p).eval (2 * x) y : ℝ) - (n : ℝ)| *
              (P.K₀ (N : ℝ) / (N : ℝ)) <
              ((N : ℝ) / (2 * P.K₀ (N : ℝ))) * (P.K₀ (N : ℝ) / (N : ℝ)) :=
            mul_lt_mul_of_pos_right hlt (div_pos hK0_pos hN_pos)
          have h2 : ((N : ℝ) / (2 * P.K₀ (N : ℝ))) * (P.K₀ (N : ℝ) / (N : ℝ)) = 1 / 2 := by
            field_simp [hK0_pos.ne', hN_pos.ne']
          linarith
      _ ≤ ∑ p ∈ F, Sec3.hatFnFT ((((Sec5b.tag w p).eval (2 * x) y - n : ℤ) : ℝ) *
            (P.K₀ (N : ℝ) / (N : ℝ))) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => hatFnFT_nonneg _)
  have hTd_le : Sec3.paramT (N : ℝ) ^ d ≤ Sec3.paramT (N : ℝ) ^ P.Θ₁ :=
    Real.rpow_le_rpow_of_exponent_le hT_ge1 hd_le
  unfold archimedeanFactor
  have hcoeff_nonneg : 0 ≤ P.K₀ (N : ℝ) / (N : ℝ) := div_nonneg hK0_pos.le hN_pos.le
  calc (c₁ / 5) * Sec3.paramT (N : ℝ) ^ Sec3.delta / (N : ℝ) -
        (2 * B₁ / 5) * Sec3.paramT (N : ℝ) ^ P.Θ₁ * P.K₀ (N : ℝ) / (N : ℝ)
      ≤ (c₁ / 5) * Sec3.paramT (N : ℝ) ^ Sec3.delta / (N : ℝ) -
          (2 * B₁ / 5) * Sec3.paramT (N : ℝ) ^ d * P.K₀ (N : ℝ) / (N : ℝ) := by
        have : (2 * B₁ / 5) * Sec3.paramT (N : ℝ) ^ d * P.K₀ (N : ℝ) / (N : ℝ) ≤
            (2 * B₁ / 5) * Sec3.paramT (N : ℝ) ^ P.Θ₁ * P.K₀ (N : ℝ) / (N : ℝ) := by
          gcongr
        linarith
    _ = (P.K₀ (N : ℝ) / (N : ℝ)) * ((2 / 5 : ℝ) *
          (c₁ * Sec3.paramT (N : ℝ) ^ Sec3.delta / (2 * P.K₀ (N : ℝ)) -
            B₁ * Sec3.paramT (N : ℝ) ^ d)) := by
        field_simp [hK0_pos.ne', hN_pos.ne']
    _ ≤ (P.K₀ (N : ℝ) / (N : ℝ)) * ((2 / 5 : ℝ) * (F'.card : ℝ)) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hcount (by norm_num)) hcoeff_nonneg
    _ ≤ (P.K₀ (N : ℝ) / (N : ℝ)) * ∑ p ∈ F,
          Sec3.hatFnFT ((((Sec5b.tag w p).eval (2 * x) y - n : ℤ) : ℝ) *
            (P.K₀ (N : ℝ) / (N : ℝ))) :=
        mul_le_mul_of_nonneg_left hF'_sum hcoeff_nonneg

section Sec6bWeightHelpers

private theorem sum_moebius_divisors_eq (n : ℕ) :
    ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ) = if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f n) ArithmeticFunction.moebius_mul_coe_zeta
  rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  exact h

private theorem sw_mem_Icc (Υ : Sec3.SmoothWeight) {x : ℝ} (hx : Υ x ≠ 0) :
    x ∈ Set.Icc (1 : ℝ) 2 :=
  Υ.tsupport_subset (subset_tsupport _ (Function.mem_support.mpr hx))

private theorem sw_eq_zero_of_not_mem (Υ : Sec3.SmoothWeight) {x : ℝ} (hx : x ∉ Set.Icc (1 : ℝ) 2) :
    Υ x = 0 := by
  by_contra h
  exact hx (sw_mem_Icc Υ h)

private theorem sw_deriv_bound (Υ : Sec3.SmoothWeight) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x : ℝ, ‖deriv Υ x‖ ≤ L := by
  have hcont : Continuous (deriv Υ) := Υ.contDiff.continuous_deriv (by simp)
  obtain ⟨L, hL⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max 0 L, le_max_left _ _, fun x => ?_⟩
  by_cases hx : x ∈ Set.Icc (1 : ℝ) 2
  · exact (hL x hx).trans (le_max_right _ _)
  · have hnot : x ∉ tsupport Υ := fun hmem => hx (Υ.tsupport_subset hmem)
    have hev : Υ =ᶠ[nhds x] (fun _ => (0 : ℝ)) := by
      filter_upwards [(isClosed_tsupport Υ).isOpen_compl.mem_nhds hnot] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    have hderiv0 : deriv Υ x = 0 := by rw [hev.deriv_eq, deriv_const]
    rw [hderiv0, norm_zero]
    exact le_max_left _ _

private theorem sw_max_bound (Υ : Sec3.SmoothWeight) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, Υ x ≤ M := by
  have hcont : Continuous Υ := Υ.contDiff.continuous
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max 0 M, le_max_left _ _, fun x => ?_⟩
  by_cases hx : x ∈ Set.Icc (1 : ℝ) 2
  · exact le_trans (le_trans (le_abs_self _) (hM x hx)) (le_max_right _ _)
  · rw [sw_eq_zero_of_not_mem Υ hx]
    exact le_max_left _ _

private theorem sw_step_finsum_eq (Υ : Sec3.SmoothWeight) {h : ℝ} (hh : 0 < h) :
    (∑ᶠ k : ℤ, Υ (h * (k : ℝ))) = ∑ k ∈ Finset.Icc (⌊1 / h⌋ - 1) ⌈2 / h⌉, Υ (h * (k : ℝ)) := by
  apply finsum_eq_sum_of_support_subset
  intro k hk
  rw [Function.mem_support] at hk
  obtain ⟨h1, h2⟩ := sw_mem_Icc Υ hk
  rw [Finset.mem_coe, Finset.mem_Icc]
  have hlo : 1 / h ≤ (k : ℝ) := (div_le_iff₀ hh).mpr (by linarith)
  have hhi : (k : ℝ) ≤ 2 / h := (le_div_iff₀ hh).mpr (by linarith)
  have hfl : ⌊1 / h⌋ ≤ k := Int.floor_le_iff.mpr (by linarith [Int.floor_le (1 / h)])
  have hce : k ≤ ⌈2 / h⌉ := Int.le_ceil_iff.mpr (by linarith [Int.le_ceil (2 / h)])
  exact ⟨by omega, hce⟩

private theorem sw_step_abs_sub_le (Υ : Sec3.SmoothWeight) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
      |h * (∑ᶠ k : ℤ, Υ (h * (k : ℝ))) - 1| ≤ 5 * L * h := by
  obtain ⟨L, hL0, hL⟩ := sw_deriv_bound Υ
  refine ⟨L, hL0, fun h hh hh1 => ?_⟩
  have hdiff : ∀ x : ℝ, DifferentiableAt ℝ Υ x :=
    fun x => (Υ.contDiff.differentiable (by simp)).differentiableAt
  have hcont : Continuous Υ := Υ.contDiff.continuous
  have hstep : ∀ k : ℤ,
      |h * Υ (h * (k : ℝ)) - ∫ x in (h * (k : ℝ))..(h * ((k : ℝ) + 1)), Υ x| ≤ L * h ^ 2 := by
    intro k
    have hab : h * (k : ℝ) ≤ h * ((k : ℝ) + 1) := by nlinarith
    have hpt_hi : ∀ x ∈ Set.Icc (h * (k : ℝ)) (h * ((k : ℝ) + 1)),
        Υ (h * (k : ℝ)) ≤ Υ x + L * h := by
      intro x hx
      have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := Υ)
        (fun y _ => hdiff y) (fun y _ => hL y) convex_univ (Set.mem_univ x)
        (Set.mem_univ (h * (k : ℝ)))
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
      have hdist : |h * (k : ℝ) - x| ≤ h := by
        rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
      linarith [le_abs_self (Υ (h * (k : ℝ)) - Υ x), mul_le_mul_of_nonneg_left hdist hL0]
    have hpt_lo : ∀ x ∈ Set.Icc (h * (k : ℝ)) (h * ((k : ℝ) + 1)),
        Υ x - L * h ≤ Υ (h * (k : ℝ)) := by
      intro x hx
      have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := Υ)
        (fun y _ => hdiff y) (fun y _ => hL y) convex_univ (Set.mem_univ (h * (k : ℝ)))
        (Set.mem_univ x)
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
      have hdist : |x - h * (k : ℝ)| ≤ h := by
        rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
      linarith [le_abs_self (Υ x - Υ (h * (k : ℝ))), mul_le_mul_of_nonneg_left hdist hL0]
    have hmono_hi := intervalIntegral.integral_mono_on hab intervalIntegrable_const
      ((hcont.intervalIntegrable (μ := MeasureTheory.volume) _ _).add intervalIntegrable_const) hpt_hi
    have hmono_lo := intervalIntegral.integral_mono_on hab
      ((hcont.intervalIntegrable (μ := MeasureTheory.volume) _ _).sub intervalIntegrable_const)
      intervalIntegrable_const hpt_lo
    rw [intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_add (hcont.intervalIntegrable (μ := MeasureTheory.volume) _ _)
        intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul] at hmono_hi
    rw [intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_sub (hcont.intervalIntegrable (μ := MeasureTheory.volume) _ _)
        intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul] at hmono_lo
    have hlen : h * ((k : ℝ) + 1) - h * (k : ℝ) = h := by ring
    rw [hlen] at hmono_hi hmono_lo
    rw [abs_le]; constructor <;> nlinarith
  set K₁ : ℤ := ⌊1 / h⌋ - 1
  set K₂ : ℤ := ⌈2 / h⌉
  have hK1_lt : (K₁ : ℝ) < 1 / h := by
    have : (⌊1 / h⌋ : ℝ) ≤ 1 / h := Int.floor_le (1 / h)
    dsimp only [K₁]; push_cast; linarith
  have hK2_ge : 2 / h ≤ (K₂ : ℝ) := Int.le_ceil (2 / h)
  have hK12 : K₁ ≤ K₂ := by
    have hlt : (K₁ : ℝ) < (K₂ : ℝ) := by
      have : 1 / h ≤ 2 / h := div_le_div_of_nonneg_right (by norm_num) hh.le
      linarith
    exact_mod_cast hlt.le
  set m : ℕ := (K₂ + 1 - K₁).toNat
  have hm_cast : (m : ℤ) = K₂ + 1 - K₁ := Int.toNat_of_nonneg (by omega)
  have htele :
      (∑ k ∈ Finset.Icc K₁ K₂, ∫ x in (h * (k : ℝ))..(h * ((k : ℝ) + 1)), Υ x) =
        ∫ x in (h * (K₁ : ℝ))..(h * ((K₁ : ℝ) + (m : ℝ))), Υ x := by
    let a : ℕ → ℝ := fun j => h * ((K₁ : ℝ) + (j : ℝ))
    have hbij : (∑ k ∈ Finset.Icc K₁ K₂, ∫ x in (h * (k : ℝ))..(h * ((k : ℝ) + 1)), Υ x) =
        ∑ j ∈ Finset.range m, ∫ x in a j..a (j + 1), Υ x := by
      refine Finset.sum_nbij (fun k => (k - K₁).toNat) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
      · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂; dsimp only at heq; omega
      · intro j hj; rw [Finset.mem_coe, Finset.mem_range] at hj
        exact ⟨K₁ + (j : ℤ), Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
          by dsimp only; omega⟩
      · intro k hk
        rw [Finset.mem_Icc] at hk
        have hcast : ((K₁ : ℝ) + (((k - K₁).toNat : ℕ) : ℝ)) = (k : ℝ) := by
          have hZ : K₁ + ((k - K₁).toNat : ℤ) = k := by omega
          exact_mod_cast hZ
        simp only [a, Nat.cast_add, Nat.cast_one, ← add_assoc, hcast]
    rw [hbij, intervalIntegral.sum_integral_adjacent_intervals (μ := MeasureTheory.volume)
      fun j _ => hcont.intervalIntegrable _ _]
    simp only [a, Nat.cast_zero, add_zero]
  have hint_eq_one : (∫ x in (h * (K₁ : ℝ))..(h * ((K₁ : ℝ) + (m : ℝ))), Υ x) = 1 := by
    have hle_end : h * (K₁ : ℝ) ≤ h * ((K₁ : ℝ) + (m : ℝ)) := by
      have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      nlinarith
    have hlo_lt : h * (K₁ : ℝ) < 1 := by
      have := mul_lt_mul_of_pos_left hK1_lt hh
      rwa [mul_one_div_cancel hh.ne'] at this
    have hhi_gt : 2 < h * ((K₁ : ℝ) + (m : ℝ)) := by
      have hKm : (K₁ : ℝ) + (m : ℝ) = (K₂ : ℝ) + 1 := by
        have hZ : K₁ + (m : ℤ) = K₂ + 1 := by omega
        exact_mod_cast hZ
      rw [hKm]
      have h1 : 2 ≤ h * (K₂ : ℝ) := by
        have := mul_le_mul_of_nonneg_left hK2_ge hh.le
        rwa [mul_div_cancel₀ _ hh.ne'] at this
      linarith
    rw [intervalIntegral.integral_of_le hle_end]
    have hfull : (∫ x in Set.Ioc (h * (K₁ : ℝ)) (h * ((K₁ : ℝ) + (m : ℝ))), Υ x) = ∫ x : ℝ, Υ x := by
      refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
      apply sw_eq_zero_of_not_mem Υ
      intro hmem
      exact hx ⟨lt_of_lt_of_le hlo_lt hmem.1, le_of_lt (lt_of_le_of_lt hmem.2 hhi_gt)⟩
    rw [hfull, Υ.integral_eq_one]
  have hcard_le : ((Finset.Icc K₁ K₂).card : ℝ) ≤ 5 / h := by
    have hcard_eq : (Finset.Icc K₁ K₂).card = m := by rw [Int.card_Icc]
    rw [hcard_eq]
    have h1 : (m : ℝ) = (K₂ : ℝ) + 1 - (K₁ : ℝ) := by exact_mod_cast hm_cast
    have hK2 : (K₂ : ℝ) < 2 / h + 1 := Int.ceil_lt_add_one (2 / h)
    have hK1_lo : 1 / h - 2 < (K₁ : ℝ) := by
      have := Int.sub_one_lt_floor (1 / h)
      dsimp only [K₁]; push_cast; linarith
    have h4 : (4 : ℝ) ≤ 4 / h := by
      rw [le_div_iff₀ hh]; linarith
    have h21 : 2 / h - 1 / h = 1 / h := by ring
    have h14 : 1 / h + 4 / h = 5 / h := by ring
    linarith
  have hsub : h * ∑ k ∈ Finset.Icc K₁ K₂, Υ (h * (k : ℝ)) - 1 =
      ∑ k ∈ Finset.Icc K₁ K₂, (h * Υ (h * (k : ℝ)) -
        ∫ x in (h * (k : ℝ))..(h * ((k : ℝ) + 1)), Υ x) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, htele, hint_eq_one]
  rw [sw_step_finsum_eq Υ hh, hsub]
  calc |∑ k ∈ Finset.Icc K₁ K₂, (h * Υ (h * (k : ℝ)) -
          ∫ x in (h * (k : ℝ))..(h * ((k : ℝ) + 1)), Υ x)|
      ≤ ∑ k ∈ Finset.Icc K₁ K₂, |h * Υ (h * (k : ℝ)) -
          ∫ x in (h * (k : ℝ))..(h * ((k : ℝ) + 1)), Υ x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.Icc K₁ K₂, L * h ^ 2 := Finset.sum_le_sum fun k _ => hstep k
    _ = ((Finset.Icc K₁ K₂).card : ℝ) * (L * h ^ 2) := by simp
    _ ≤ (5 / h) * (L * h ^ 2) := mul_le_mul_of_nonneg_right hcard_le (by positivity)
    _ = 5 * L * h := by field_simp [hh.ne']

private theorem sw_step_trivial_bound (Υ : Sec3.SmoothWeight) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ h : ℝ, 0 < h → (∑ᶠ k : ℤ, Υ (h * (k : ℝ))) ≤ 7 * M / h := by
  obtain ⟨M, hM0, hM⟩ := sw_max_bound Υ
  refine ⟨M, hM0, fun h hh => ?_⟩
  by_cases hh2 : 2 < h
  · have hzero : ∀ k : ℤ, Υ (h * (k : ℝ)) = 0 := by
      intro k
      apply sw_eq_zero_of_not_mem Υ
      intro hmem
      rcases le_or_gt k 0 with hk | hk
      · have : (k : ℝ) ≤ 0 := by exact_mod_cast hk
        nlinarith [hmem.1]
      · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        nlinarith [hmem.2]
    simp_rw [hzero]
    rw [finsum_zero]
    positivity
  · push Not at hh2
    have hsub : (Function.support fun k : ℤ => Υ (h * (k : ℝ))) ⊆
        (Finset.Icc ⌊1 / h⌋ ⌈2 / h⌉ : Set ℤ) := by
      intro k hk
      rw [Function.mem_support] at hk
      obtain ⟨h1, h2⟩ := sw_mem_Icc Υ hk
      rw [Finset.mem_coe, Finset.mem_Icc]
      have hlo : 1 / h ≤ (k : ℝ) := (div_le_iff₀ hh).mpr (by linarith)
      have hhi : (k : ℝ) ≤ 2 / h := (le_div_iff₀ hh).mpr (by linarith)
      exact ⟨Int.floor_le_iff.mpr (by linarith [Int.floor_le (1 / h)]),
        Int.le_ceil_iff.mpr (by linarith [Int.le_ceil (2 / h)])⟩
    rw [finsum_eq_sum_of_support_subset _ hsub]
    have hK12 : ⌊1 / h⌋ ≤ ⌈2 / h⌉ := by
      have h1 : (⌊1 / h⌋ : ℝ) ≤ 1 / h := Int.floor_le _
      have h2 : 2 / h ≤ (⌈2 / h⌉ : ℝ) := Int.le_ceil _
      have h3 : 1 / h ≤ 2 / h := div_le_div_of_nonneg_right (by norm_num) hh.le
      exact_mod_cast le_trans h1 (le_trans h3 h2)
    have hcard : ((Finset.Icc ⌊1 / h⌋ ⌈2 / h⌉).card : ℝ) ≤ 7 / h := by
      rw [Int.card_Icc]
      have htoNat : (((⌈2 / h⌉ + 1 - ⌊1 / h⌋).toNat : ℕ) : ℝ) = (⌈2 / h⌉ : ℝ) + 1 - (⌊1 / h⌋ : ℝ) := by
        have hZ : ((⌈2 / h⌉ + 1 - ⌊1 / h⌋).toNat : ℤ) = ⌈2 / h⌉ + 1 - ⌊1 / h⌋ :=
          Int.toNat_of_nonneg (by omega)
        exact_mod_cast hZ
      rw [htoNat]
      have hK2 : (⌈2 / h⌉ : ℝ) < 2 / h + 1 := Int.ceil_lt_add_one _
      have hK1 : 1 / h - 1 < (⌊1 / h⌋ : ℝ) := Int.sub_one_lt_floor _
      have h3 : (3 : ℝ) ≤ 6 / h := by rw [le_div_iff₀ hh]; linarith
      have h21 : 2 / h - 1 / h = 1 / h := by ring
      have h16 : 1 / h + 6 / h = 7 / h := by ring
      linarith
    calc ∑ k ∈ Finset.Icc ⌊1 / h⌋ ⌈2 / h⌉, Υ (h * (k : ℝ))
        ≤ ∑ _k ∈ Finset.Icc ⌊1 / h⌋ ⌈2 / h⌉, M := Finset.sum_le_sum fun k _ => hM _
      _ = ((Finset.Icc ⌊1 / h⌋ ⌈2 / h⌉).card : ℝ) * M := by simp
      _ ≤ (7 / h) * M := mul_le_mul_of_nonneg_right hcard hM0
      _ = 7 * M / h := by ring

private noncomputable def divWeightSum (Υ : Sec3.SmoothWeight) (X : ℝ) (d : ℕ) : ℝ :=
  ∑ᶠ xy : ℤ × ℤ,
    if (d : ℤ) ∣ 2 * xy.1 ∧ (d : ℤ) ∣ xy.2 then
      Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X)
    else 0

private theorem divWeightSum_eq_prod (Υ : Sec3.SmoothWeight) {X : ℝ} (hX : 0 < X)
    {d : ℕ} (hd : 1 ≤ d) :
    divWeightSum Υ X d =
      (if d % 2 = 1 then
        (∑ᶠ k : ℤ, Υ ((2 * (d : ℝ) / X) * (k : ℝ)))
      else
        (∑ᶠ k : ℤ, Υ (((d : ℝ) / X) * (k : ℝ)))) *
      (∑ᶠ l : ℤ, Υ (((d : ℝ) / X) * (l : ℝ))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  let B : ℤ := ⌈2 * X⌉ + 1
  have hB : 2 * X ≤ (B : ℝ) := by dsimp only [B]; push_cast; linarith [Int.le_ceil (2 * X)]
  have hB_pos : (1 : ℤ) ≤ B := by
    have : (0 : ℝ) < (B : ℝ) := by linarith
    have : (0 : ℤ) < B := by exact_mod_cast this
    omega
  let SB : Finset ℤ := Finset.Icc 1 B
  have hfin_l : (∑ᶠ l : ℤ, Υ (((d : ℝ) / X) * (l : ℝ))) =
      ∑ l ∈ SB, Υ (((d : ℝ) / X) * (l : ℝ)) := by
    apply finsum_eq_sum_of_support_subset
    intro l hl
    rw [Function.mem_support] at hl
    obtain ⟨h1, h2⟩ := sw_mem_Icc Υ hl
    have hhd : 0 < (d : ℝ) / X := div_pos hd_pos hX
    have hl1 : 0 < (l : ℝ) := by nlinarith
    have hl2 : (l : ℝ) ≤ 2 * X := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have hmul : (d : ℝ) * (l : ℝ) ≤ 2 * X := by
        have := (div_mul_eq_mul_div (d : ℝ) X (l : ℝ)) ▸ h2
        exact (div_le_iff₀ hX).mp (by linarith)
      nlinarith
    rw [Finset.mem_coe, Finset.mem_Icc]
    have hlZ1 : 1 ≤ l := by
      have : (0 : ℤ) < l := by exact_mod_cast hl1
      omega
    exact ⟨hlZ1, by exact_mod_cast (by linarith : (l : ℝ) ≤ (B : ℝ))⟩
  have hxy_bounds : ∀ xy : ℤ × ℤ,
      Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) ≠ 0 →
        1 ≤ xy.1 ∧ xy.1 ≤ B ∧ 1 ≤ xy.2 ∧ xy.2 ≤ B := by
    intro xy hmul
    have hx := sw_mem_Icc Υ (left_ne_zero_of_mul hmul)
    have hy := sw_mem_Icc Υ (right_ne_zero_of_mul hmul)
    have hx1 : 0 < 2 * (xy.1 : ℝ) := by have := (le_div_iff₀ hX).mp hx.1; linarith
    have hx2 : 2 * (xy.1 : ℝ) ≤ 2 * X := (div_le_iff₀ hX).mp hx.2
    have hy1 : 0 < (xy.2 : ℝ) := by have := (le_div_iff₀ hX).mp hy.1; linarith
    have hy2 : (xy.2 : ℝ) ≤ 2 * X := (div_le_iff₀ hX).mp hy.2
    have hxZ1 : 1 ≤ xy.1 := by
      have : (0 : ℤ) < xy.1 := by exact_mod_cast (by linarith : (0 : ℝ) < (xy.1 : ℝ))
      omega
    have hyZ1 : 1 ≤ xy.2 := by
      have : (0 : ℤ) < xy.2 := by exact_mod_cast hy1
      omega
    exact ⟨hxZ1, by exact_mod_cast (by linarith : (xy.1 : ℝ) ≤ (B : ℝ)),
           hyZ1, by exact_mod_cast (by linarith : (xy.2 : ℝ) ≤ (B : ℝ))⟩
  rw [hfin_l]
  split_ifs with hodd
  · let S : Finset (ℤ × ℤ) := Finset.Icc 1 ((d : ℤ) * B) ×ˢ Finset.Icc 1 ((d : ℤ) * B)
    have hsupp_xy : (Function.support fun xy : ℤ × ℤ =>
        if (d : ℤ) ∣ 2 * xy.1 ∧ (d : ℤ) ∣ xy.2 then
          Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X)
        else 0) ⊆ (S : Set (ℤ × ℤ)) := by
      intro xy hxy
      rw [Function.mem_support] at hxy
      have hmul : Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) ≠ 0 :=
        fun h0 => hxy (by simp [h0])
      obtain ⟨hx1, hx2, hy1, hy2⟩ := hxy_bounds xy hmul
      have hd1 : (1 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
      exact ⟨⟨hx1, by nlinarith⟩, ⟨hy1, by nlinarith⟩⟩
    unfold divWeightSum
    rw [finsum_eq_sum_of_support_subset _ hsupp_xy]
    have hfin_k : (∑ᶠ k : ℤ, Υ ((2 * (d : ℝ) / X) * (k : ℝ))) =
        ∑ k ∈ SB, Υ ((2 * (d : ℝ) / X) * (k : ℝ)) := by
      apply finsum_eq_sum_of_support_subset
      intro k hk
      rw [Function.mem_support] at hk
      obtain ⟨h1, h2⟩ := sw_mem_Icc Υ hk
      have hhd : 0 < 2 * (d : ℝ) / X := div_pos (by positivity) hX
      have hk1 : 0 < (k : ℝ) := by nlinarith
      have hk2 : (k : ℝ) ≤ 2 * X := by
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        have hmul : 2 * (d : ℝ) * (k : ℝ) ≤ 2 * X := by
          have : 2 * (d : ℝ) * (k : ℝ) / X ≤ 2 := by
            have heq : 2 * (d : ℝ) / X * (k : ℝ) = 2 * (d : ℝ) * (k : ℝ) / X := by ring
            linarith
          exact (div_le_iff₀ hX).mp this
        nlinarith
      rw [Finset.mem_coe, Finset.mem_Icc]
      have hkZ1 : 1 ≤ k := by
        have : (0 : ℤ) < k := by exact_mod_cast hk1
        omega
      exact ⟨hkZ1, by exact_mod_cast (by linarith : (k : ℝ) ≤ (B : ℝ))⟩
    have hcop : IsCoprime (d : ℤ) 2 := by
      have : Nat.Coprime d 2 := by
        rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]; omega
      exact_mod_cast this.isCoprime
    rw [hfin_k, Finset.sum_mul_sum, ← Finset.sum_product', ← Finset.sum_filter]
    refine Finset.sum_bij (fun xy _ => (xy.1 / (d : ℤ), xy.2 / (d : ℤ))) ?_ ?_ ?_ ?_
    · intro xy hxy
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, S, SB] at hxy ⊢
      have hd_dvd_x : (d : ℤ) ∣ xy.1 := hcop.dvd_of_dvd_mul_left hxy.2.1
      have hq1 : (d : ℤ) * (xy.1 / (d : ℤ)) = xy.1 := Int.mul_ediv_cancel' hd_dvd_x
      have hq2 : (d : ℤ) * (xy.2 / (d : ℤ)) = xy.2 := Int.mul_ediv_cancel' hxy.2.2
      exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
    · intro xy₁ h₁ xy₂ h₂ heq
      simp only [Finset.mem_filter] at h₁ h₂
      have hx₁ := hcop.dvd_of_dvd_mul_left h₁.2.1
      have hx₂ := hcop.dvd_of_dvd_mul_left h₂.2.1
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      dsimp only at h1 h2
      exact Prod.ext
        (by rw [← Int.mul_ediv_cancel' hx₁, ← Int.mul_ediv_cancel' hx₂, h1])
        (by rw [← Int.mul_ediv_cancel' h₁.2.2, ← Int.mul_ediv_cancel' h₂.2.2, h2])
    · intro kl hkl
      simp only [Finset.mem_product, Finset.mem_Icc, SB] at hkl
      refine ⟨((d : ℤ) * kl.1, (d : ℤ) * kl.2), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, S]
        have hd1 : (1 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd
        exact ⟨⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩,
               ⟨2 * kl.1, by ring⟩, ⟨kl.2, by ring⟩⟩
      · exact Prod.ext (Int.mul_ediv_cancel_left _ (by omega)) (Int.mul_ediv_cancel_left _ (by omega))
    · intro xy hxy
      simp only [Finset.mem_filter] at hxy
      have hqx : (d : ℤ) * (xy.1 / (d : ℤ)) = xy.1 := Int.mul_ediv_cancel' (hcop.dvd_of_dvd_mul_left hxy.2.1)
      have hqy : (d : ℤ) * (xy.2 / (d : ℤ)) = xy.2 := Int.mul_ediv_cancel' hxy.2.2
      have hqxR : (d : ℝ) * ((xy.1 / (d : ℤ) : ℤ) : ℝ) = (xy.1 : ℝ) := by exact_mod_cast hqx
      have hqyR : (d : ℝ) * ((xy.2 / (d : ℤ) : ℤ) : ℝ) = (xy.2 : ℝ) := by exact_mod_cast hqy
      congr 1
      · congr 1; rw [← hqxR]; ring
      · congr 1; rw [← hqyR]; ring
  · let d' : ℕ := d / 2
    have hd_eq : d = 2 * d' := by omega
    have hd'_1 : 1 ≤ d' := by omega
    let S : Finset (ℤ × ℤ) := Finset.Icc 1 ((d' : ℤ) * B) ×ˢ Finset.Icc 1 ((d : ℤ) * B)
    have hsupp_xy : (Function.support fun xy : ℤ × ℤ =>
        if (d : ℤ) ∣ 2 * xy.1 ∧ (d : ℤ) ∣ xy.2 then
          Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X)
        else 0) ⊆ (S : Set (ℤ × ℤ)) := by
      intro xy hxy
      rw [Function.mem_support] at hxy
      have hmul : Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) ≠ 0 :=
        fun h0 => hxy (by simp [h0])
      obtain ⟨hx1, hx2, hy1, hy2⟩ := hxy_bounds xy hmul
      have hd1 : (1 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd
      have hd'1 : (1 : ℤ) ≤ (d' : ℤ) := by exact_mod_cast hd'_1
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
      exact ⟨⟨hx1, by nlinarith⟩, ⟨hy1, by nlinarith⟩⟩
    unfold divWeightSum
    rw [finsum_eq_sum_of_support_subset _ hsupp_xy, Finset.sum_mul_sum,
      ← Finset.sum_product', ← Finset.sum_filter]
    have hdvd_iff : ∀ x : ℤ, (d : ℤ) ∣ 2 * x ↔ (d' : ℤ) ∣ x := fun x => by
      have hdZ : (d : ℤ) = 2 * (d' : ℤ) := by exact_mod_cast hd_eq
      rw [hdZ]
      exact mul_dvd_mul_iff_left (by decide : (2 : ℤ) ≠ 0)
    refine Finset.sum_bij (fun xy _ => (xy.1 / (d' : ℤ), xy.2 / (d : ℤ))) ?_ ?_ ?_ ?_
    · intro xy hxy
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, S, SB] at hxy ⊢
      have hx_dvd : (d' : ℤ) ∣ xy.1 := (hdvd_iff xy.1).mp hxy.2.1
      have hq1 : (d' : ℤ) * (xy.1 / (d' : ℤ)) = xy.1 := Int.mul_ediv_cancel' hx_dvd
      have hq2 : (d : ℤ) * (xy.2 / (d : ℤ)) = xy.2 := Int.mul_ediv_cancel' hxy.2.2
      exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
    · intro xy₁ h₁ xy₂ h₂ heq
      simp only [Finset.mem_filter] at h₁ h₂
      have hx₁ := (hdvd_iff xy₁.1).mp h₁.2.1
      have hx₂ := (hdvd_iff xy₂.1).mp h₂.2.1
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      dsimp only at h1 h2
      exact Prod.ext
        (by rw [← Int.mul_ediv_cancel' hx₁, ← Int.mul_ediv_cancel' hx₂, h1])
        (by rw [← Int.mul_ediv_cancel' h₁.2.2, ← Int.mul_ediv_cancel' h₂.2.2, h2])
    · intro kl hkl
      simp only [Finset.mem_product, Finset.mem_Icc, SB] at hkl
      refine ⟨((d' : ℤ) * kl.1, (d : ℤ) * kl.2), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, S]
        have hd1 : (1 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd
        have hd'1 : (1 : ℤ) ≤ (d' : ℤ) := by exact_mod_cast hd'_1
        exact ⟨⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩,
               (hdvd_iff _).mpr ⟨kl.1, rfl⟩, ⟨kl.2, rfl⟩⟩
      · exact Prod.ext (Int.mul_ediv_cancel_left _ (by omega)) (Int.mul_ediv_cancel_left _ (by omega))
    · intro xy hxy
      simp only [Finset.mem_filter] at hxy
      have hqx : (d' : ℤ) * (xy.1 / (d' : ℤ)) = xy.1 := Int.mul_ediv_cancel' ((hdvd_iff xy.1).mp hxy.2.1)
      have hqy : (d : ℤ) * (xy.2 / (d : ℤ)) = xy.2 := Int.mul_ediv_cancel' hxy.2.2
      have hdZ : (d : ℤ) = 2 * (d' : ℤ) := by exact_mod_cast hd_eq
      have h2x : (d : ℤ) * (xy.1 / (d' : ℤ)) = 2 * xy.1 := by rw [hdZ]; linarith
      have h2xR : (d : ℝ) * ((xy.1 / (d' : ℤ) : ℤ) : ℝ) = 2 * (xy.1 : ℝ) := by exact_mod_cast h2x
      have hqyR : (d : ℝ) * ((xy.2 / (d : ℤ) : ℤ) : ℝ) = (xy.2 : ℝ) := by exact_mod_cast hqy
      congr 1
      · congr 1; rw [← h2xR]; ring
      · congr 1; rw [← hqyR]; ring

private theorem divWeightSum_nonneg (Υ : Sec3.SmoothWeight) (X : ℝ) (d : ℕ) :
    0 ≤ divWeightSum Υ X d :=
  finsum_nonneg fun _ => by split_ifs; exact mul_nonneg (Υ.nonneg _) (Υ.nonneg _); exact le_rfl

private theorem divWeightSum_le_trivial (Υ : Sec3.SmoothWeight) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {X : ℝ}, 0 < X → ∀ {d : ℕ}, 1 ≤ d →
      divWeightSum Υ X d ≤ 49 * M ^ 2 * X ^ 2 / (d : ℝ) ^ 2 := by
  obtain ⟨M, hM0, hM⟩ := sw_step_trivial_bound Υ
  refine ⟨M, hM0, fun {X} hX {d} hd => ?_⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  rw [divWeightSum_eq_prod Υ hX hd]
  have h1 : (∑ᶠ l : ℤ, Υ (((d : ℝ) / X) * (l : ℝ))) ≤ 7 * M * X / (d : ℝ) := by
    have := hM ((d : ℝ) / X) (div_pos hd_pos hX)
    rwa [div_div_eq_mul_div] at this
  have h2 : (if d % 2 = 1 then ∑ᶠ k : ℤ, Υ ((2 * (d : ℝ) / X) * (k : ℝ))
      else ∑ᶠ k : ℤ, Υ (((d : ℝ) / X) * (k : ℝ))) ≤ 7 * M * X / (d : ℝ) := by
    split_ifs
    · have := hM (2 * (d : ℝ) / X) (div_pos (by positivity) hX)
      calc (∑ᶠ k : ℤ, Υ ((2 * (d : ℝ) / X) * (k : ℝ)))
          ≤ 7 * M / (2 * (d : ℝ) / X) := this
        _ = (7 * M * X / (d : ℝ)) / 2 := by field_simp [hX.ne', hd_pos.ne']
        _ ≤ 7 * M * X / (d : ℝ) := by linarith [show 0 ≤ 7 * M * X / (d : ℝ) by positivity]
    · exact h1
  calc _ ≤ (7 * M * X / (d : ℝ)) * (7 * M * X / (d : ℝ)) :=
        mul_le_mul h2 h1 (finsum_nonneg fun _ => Υ.nonneg _) (by positivity)
    _ = 49 * M ^ 2 * X ^ 2 / (d : ℝ) ^ 2 := by ring

private theorem divWeightSum_le_riemann (Υ : Sec3.SmoothWeight) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ {X : ℝ}, 0 < X → ∀ {d : ℕ}, 1 ≤ d → (d : ℝ) / X ≤ h₀ →
      divWeightSum Υ X d ≤ 4 * X ^ 2 / (d : ℝ) ^ 2 := by
  obtain ⟨L, hL0, hL⟩ := sw_step_abs_sub_le Υ
  have h5L : 0 < 5 * L + 1 := by linarith
  refine ⟨min 1 (1 / (5 * L + 1)) / 2, by positivity, fun {X} hX {d} hd hdX => ?_⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hbound : ∀ {h : ℝ}, 0 < h → h ≤ min 1 (1 / (5 * L + 1)) →
      (∑ᶠ k : ℤ, Υ (h * (k : ℝ))) ≤ 2 / h := by
    intro h hh hhle
    have hh1 : h ≤ 1 := hhle.trans (min_le_left _ _)
    have hhL : h ≤ 1 / (5 * L + 1) := hhle.trans (min_le_right _ _)
    have habs := hL h hh hh1
    have h5Lh : 5 * L * h ≤ 1 := by
      have : h * (5 * L + 1) ≤ 1 := (le_div_iff₀ h5L).mp hhL
      nlinarith
    have hle2 : h * (∑ᶠ k : ℤ, Υ (h * (k : ℝ))) ≤ 2 := by
      linarith [(abs_le.mp habs).2]
    exact (le_div_iff₀ hh).mpr (by linarith)
  have h1_le : (d : ℝ) / X ≤ min 1 (1 / (5 * L + 1)) := by
    linarith [show (0 : ℝ) < min 1 (1 / (5 * L + 1)) by positivity]
  have h2_le : 2 * (d : ℝ) / X ≤ min 1 (1 / (5 * L + 1)) := by
    have : 2 * ((d : ℝ) / X) ≤ min 1 (1 / (5 * L + 1)) := by linarith
    simpa only [mul_div_assoc] using this
  rw [divWeightSum_eq_prod Υ hX hd]
  have hb1 : (∑ᶠ l : ℤ, Υ (((d : ℝ) / X) * (l : ℝ))) ≤ 2 * X / (d : ℝ) := by
    have := hbound (div_pos hd_pos hX) h1_le
    rwa [div_div_eq_mul_div] at this
  have hb2 : (if d % 2 = 1 then ∑ᶠ k : ℤ, Υ ((2 * (d : ℝ) / X) * (k : ℝ))
      else ∑ᶠ k : ℤ, Υ (((d : ℝ) / X) * (k : ℝ))) ≤ 2 * X / (d : ℝ) := by
    split_ifs
    · have := hbound (div_pos (by positivity) hX) h2_le
      calc (∑ᶠ k : ℤ, Υ ((2 * (d : ℝ) / X) * (k : ℝ)))
          ≤ 2 / (2 * (d : ℝ) / X) := this
        _ = X / (d : ℝ) := by field_simp [hX.ne', hd_pos.ne']
        _ ≤ 2 * X / (d : ℝ) := by rw [mul_div_assoc]; linarith [div_pos hX hd_pos]
    · exact hb1
  calc _ ≤ (2 * X / (d : ℝ)) * (2 * X / (d : ℝ)) :=
        mul_le_mul hb2 hb1 (finsum_nonneg fun _ => Υ.nonneg _) (by positivity)
    _ = 4 * X ^ 2 / (d : ℝ) ^ 2 := by ring

private theorem coprime_sum_eq_sum_moebius_divWeightSum (Υ : Sec3.SmoothWeight)
    {X : ℝ} (hX : 0 < X) :
    (∑ᶠ xy : ℤ × ℤ,
      if Int.gcd (2 * xy.1) xy.2 = 1 then
        Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X)
      else 0) =
    ∑ d ∈ Finset.Icc 1 ⌊2 * X⌋₊, (ArithmeticFunction.moebius d : ℝ) * divWeightSum Υ X d := by
  let B : ℤ := ⌈2 * X⌉ + 1
  have hB : 2 * X ≤ (B : ℝ) := by dsimp only [B]; push_cast; linarith [Int.le_ceil (2 * X)]
  let S : Finset (ℤ × ℤ) := Finset.Icc 1 B ×ˢ Finset.Icc 1 B
  have hxy_mem : ∀ xy : ℤ × ℤ,
      Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) ≠ 0 →
        xy ∈ S ∧ 1 ≤ xy.2.natAbs ∧ xy.2.natAbs ≤ ⌊2 * X⌋₊ := by
    intro xy hmul
    have hx := sw_mem_Icc Υ (left_ne_zero_of_mul hmul)
    have hy := sw_mem_Icc Υ (right_ne_zero_of_mul hmul)
    have hx1 : 0 < 2 * (xy.1 : ℝ) := by have := (le_div_iff₀ hX).mp hx.1; linarith
    have hx2 : 2 * (xy.1 : ℝ) ≤ 2 * X := (div_le_iff₀ hX).mp hx.2
    have hy1 : 0 < (xy.2 : ℝ) := by have := (le_div_iff₀ hX).mp hy.1; linarith
    have hy2 : (xy.2 : ℝ) ≤ 2 * X := (div_le_iff₀ hX).mp hy.2
    have hxZ1 : 1 ≤ xy.1 := by
      have : (0 : ℤ) < xy.1 := by exact_mod_cast (by linarith : (0 : ℝ) < (xy.1 : ℝ))
      omega
    have hyZ1 : 1 ≤ xy.2 := by
      have : (0 : ℤ) < xy.2 := by exact_mod_cast hy1
      omega
    have hy_nat : (xy.2.natAbs : ℝ) = (xy.2 : ℝ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg (by omega)]
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hxZ1, by exact_mod_cast (by linarith : (xy.1 : ℝ) ≤ (B : ℝ))⟩,
            Finset.mem_Icc.mpr ⟨hyZ1, by exact_mod_cast (by linarith : (xy.2 : ℝ) ≤ (B : ℝ))⟩⟩,
            by omega, Nat.le_floor (by rw [hy_nat]; exact hy2)⟩
  have hLHS : (∑ᶠ xy : ℤ × ℤ,
      if Int.gcd (2 * xy.1) xy.2 = 1 then
        Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X)
      else 0) =
      ∑ xy ∈ S, if Int.gcd (2 * xy.1) xy.2 = 1 then
        Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) else 0 := by
    apply finsum_eq_sum_of_support_subset
    intro xy hxy
    rw [Function.mem_support] at hxy
    exact Finset.mem_coe.mpr (hxy_mem xy fun h0 => hxy (by simp [h0])).1
  have hRHS_d : ∀ d ∈ Finset.Icc 1 ⌊2 * X⌋₊,
      divWeightSum Υ X d = ∑ xy ∈ S,
        if (d : ℤ) ∣ 2 * xy.1 ∧ (d : ℤ) ∣ xy.2 then
          Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X)
        else 0 := by
    intro d _
    unfold divWeightSum
    apply finsum_eq_sum_of_support_subset
    intro xy hxy
    rw [Function.mem_support] at hxy
    exact Finset.mem_coe.mpr (hxy_mem xy fun h0 => hxy (by simp [h0])).1
  have hRHS : (∑ d ∈ Finset.Icc 1 ⌊2 * X⌋₊, (ArithmeticFunction.moebius d : ℝ) * divWeightSum Υ X d) =
      ∑ xy ∈ S, ∑ d ∈ Finset.Icc 1 ⌊2 * X⌋₊,
        (ArithmeticFunction.moebius d : ℝ) *
          if (d : ℤ) ∣ 2 * xy.1 ∧ (d : ℤ) ∣ xy.2 then
            Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X)
          else 0 := by
    rw [Finset.sum_congr rfl fun d hd => by rw [hRHS_d d hd, Finset.mul_sum], Finset.sum_comm]
  rw [hLHS, hRHS]
  refine Finset.sum_congr rfl fun xy _ => ?_
  by_cases hw : Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) = 0
  · simp [hw]
  · obtain ⟨_, hy1, hyle⟩ := hxy_mem xy hw
    let g : ℕ := Int.gcd (2 * xy.1) xy.2
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
    have hg_le : g ≤ ⌊2 * X⌋₊ := le_trans (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)) hyle
    have hmob : (if g = 1 then (1 : ℝ) else 0) =
        ∑ d ∈ Finset.Icc 1 ⌊2 * X⌋₊,
          if (d : ℤ) ∣ 2 * xy.1 ∧ (d : ℤ) ∣ xy.2 then (ArithmeticFunction.moebius d : ℝ) else 0 := by
      have h1 : (if g = 1 then (1 : ℝ) else 0) = ∑ d ∈ g.divisors, (ArithmeticFunction.moebius d : ℝ) := by
        have hz := sum_moebius_divisors_eq g
        have hcast : ((∑ d ∈ g.divisors, (ArithmeticFunction.moebius d : ℤ) : ℤ) : ℝ) =
            ((if g = 1 then (1 : ℤ) else 0 : ℤ) : ℝ) := by rw [hz]
        rw [Int.cast_sum] at hcast
        simpa only [apply_ite (Int.cast : ℤ → ℝ), Int.cast_one, Int.cast_zero] using hcast.symm
      rw [h1, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext d
      simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc, Int.natCast_dvd]
      constructor
      · rintro ⟨hdg, _⟩
        have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdg hg_pos
        have hdle : d ≤ ⌊2 * X⌋₊ := le_trans (Nat.le_of_dvd hg_pos hdg) hg_le
        have h2 := Nat.dvd_gcd_iff.mp hdg
        exact ⟨⟨hd1, hdle⟩, h2.1, h2.2⟩
      · rintro ⟨⟨hd1, _⟩, h1, h2⟩
        exact ⟨Nat.dvd_gcd h1 h2, hg_pos.ne'⟩
    calc (if g = 1 then Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) else 0)
        = (if g = 1 then (1 : ℝ) else 0) * (Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X)) := by
          split_ifs <;> ring
      _ = (∑ d ∈ Finset.Icc 1 ⌊2 * X⌋₊,
            if (d : ℤ) ∣ 2 * xy.1 ∧ (d : ℤ) ∣ xy.2 then (ArithmeticFunction.moebius d : ℝ) else 0) *
            (Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X)) := by rw [hmob]
      _ = ∑ d ∈ Finset.Icc 1 ⌊2 * X⌋₊,
            (ArithmeticFunction.moebius d : ℝ) *
              (if (d : ℤ) ∣ 2 * xy.1 ∧ (d : ℤ) ∣ xy.2 then
                Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) else 0) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun d _ => by split_ifs <;> ring

private noncomputable def cOddEven (d : ℕ) : ℝ :=
  if d % 2 = 1 then 1 / (2 * (d : ℝ) ^ 2) else 1 / (d : ℝ) ^ 2

private theorem sum_moebius_prod_le_eq_one (D : ℕ) (hD : 1 ≤ D) :
    ∑ p ∈ (Finset.Icc 1 D ×ˢ Finset.Icc 1 D).filter (fun p => p.1 * p.2 ≤ D),
      (ArithmeticFunction.moebius p.1 : ℝ) / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2) = 1 := by
  have hgrp : ∑ p ∈ (Finset.Icc 1 D ×ˢ Finset.Icc 1 D).filter (fun p => p.1 * p.2 ≤ D),
      (ArithmeticFunction.moebius p.1 : ℝ) / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2) =
      ∑ n ∈ Finset.Icc 1 D, ∑ p ∈ ((Finset.Icc 1 D ×ˢ Finset.Icc 1 D).filter
        (fun p => p.1 * p.2 ≤ D)).filter (fun p => p.1 * p.2 = n),
        (ArithmeticFunction.moebius p.1 : ℝ) / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2) := by
    symm
    refine Finset.sum_fiberwise_of_maps_to (fun p hp => ?_) _
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
    exact ⟨Nat.mul_pos hp.1.1.1 hp.1.2.1, hp.2⟩
  rw [hgrp]
  have hterm : ∀ n ∈ Finset.Icc 1 D,
      (∑ p ∈ ((Finset.Icc 1 D ×ˢ Finset.Icc 1 D).filter
        (fun p => p.1 * p.2 ≤ D)).filter (fun p => p.1 * p.2 = n),
        (ArithmeticFunction.moebius p.1 : ℝ) / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2)) =
      if n = 1 then 1 else 0 := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    have hbij : (∑ p ∈ ((Finset.Icc 1 D ×ˢ Finset.Icc 1 D).filter
        (fun p => p.1 * p.2 ≤ D)).filter (fun p => p.1 * p.2 = n),
        (ArithmeticFunction.moebius p.1 : ℝ) / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2)) =
        ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) / (n : ℝ) ^ 2 := by
      refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
        exact Nat.mem_divisors.mpr ⟨⟨p.2, hp.2.symm⟩, by omega⟩
      · intro p₁ h₁ p₂ h₂ heq
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h₁ h₂
        have h1 : p₁.1 = p₂.1 := heq
        have h2 : p₁.2 = p₂.2 := mul_left_cancel₀ (by omega : p₁.1 ≠ 0) (by rw [h₁.2, ← h₂.2, h1])
        exact Prod.ext h1 h2
      · intro d hd
        rw [Nat.mem_divisors] at hd
        have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd.1 (by omega)
        have hnd1 : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hd.1) hd1
        have hmul : d * (n / d) = n := Nat.mul_div_cancel' hd.1
        refine ⟨(d, n / d), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        exact ⟨⟨⟨⟨hd1, le_trans (Nat.le_of_dvd (by omega) hd.1) hn.2⟩,
                 ⟨hnd1, le_trans (Nat.div_le_self n d) hn.2⟩⟩, by omega⟩, hmul⟩
      · intro p hp
        simp only [Finset.mem_filter] at hp
        have hcast : (p.1 : ℝ) * (p.2 : ℝ) = (n : ℝ) := by exact_mod_cast hp.2
        rw [← mul_pow, hcast]
    rw [hbij, ← Finset.sum_div]
    have hmu : (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ)) = if n = 1 then 1 else 0 := by
      have hz := sum_moebius_divisors_eq n
      have hcast : ((∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ) : ℤ) : ℝ) =
          ((if n = 1 then (1 : ℤ) else 0 : ℤ) : ℝ) := by rw [hz]
      rw [Int.cast_sum] at hcast
      simpa only [apply_ite (Int.cast : ℤ → ℝ), Int.cast_one, Int.cast_zero] using hcast
    rw [hmu]
    split_ifs with hn1
    · subst hn1; norm_num
    · simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  have h1D : (1 : ℕ) ∈ Finset.Icc 1 D := Finset.mem_Icc.mpr ⟨le_rfl, hD⟩
  simp only [h1D, ↓reduceIte]

private theorem sum_moebius_mul_zeta_lower (k : ℕ) (hk : 1 ≤ k) :
    1 - 4 / (k : ℝ) ≤
      (∑ d ∈ Finset.Icc 1 (k * k), (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2) *
        (∑ m ∈ Finset.Icc 1 (k * k), (1 : ℝ) / (m : ℝ) ^ 2) := by
  let D : ℕ := k * k
  have hD1 : 1 ≤ D := Nat.mul_pos hk hk
  let Z_D : ℝ := ∑ m ∈ Finset.Icc 1 D, (1 : ℝ) / (m : ℝ) ^ 2
  let S_D : ℝ := ∑ d ∈ Finset.Icc 1 D, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2
  have hZ_pos : 0 < Z_D := by
    have h1 : (1 : ℝ) ≤ Z_D := by
      calc (1 : ℝ) = (1 : ℝ) / ((1 : ℕ) : ℝ) ^ 2 := by norm_num
        _ ≤ ∑ m ∈ Finset.Icc 1 D, (1 : ℝ) / (m : ℝ) ^ 2 :=
            Finset.single_le_sum (f := fun m : ℕ => (1 : ℝ) / (m : ℝ) ^ 2)
              (fun _ _ => by positivity) (Finset.mem_Icc.mpr ⟨le_rfl, hD1⟩)
    linarith
  have hZ_le2 : Z_D ≤ 2 := by
    have hsub : Finset.Icc 1 D ⊆ Finset.Ico 1 (D + 1) := by
      intro m hm; rw [Finset.mem_Icc] at hm; rw [Finset.mem_Ico]; omega
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
      (sum_inv_sq_Ico_le_two (D + 1))
  change 1 - 4 / (k : ℝ) ≤ S_D * Z_D
  have hexp : S_D * Z_D = ∑ p ∈ Finset.Icc 1 D ×ˢ Finset.Icc 1 D,
      (ArithmeticFunction.moebius p.1 : ℝ) / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2) := by
    dsimp only [S_D, Z_D]
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun p _ => by ring
  rw [hexp, ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 D ×ˢ Finset.Icc 1 D)
    (fun p => p.1 * p.2 ≤ D)]
  have hmain := sum_moebius_prod_le_eq_one D hD1
  have htail : |∑ p ∈ (Finset.Icc 1 D ×ˢ Finset.Icc 1 D).filter (fun p => ¬ p.1 * p.2 ≤ D),
      (ArithmeticFunction.moebius p.1 : ℝ) / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2)| ≤ 4 / (k : ℝ) := by
    have hsub : (Finset.Icc 1 D ×ˢ Finset.Icc 1 D).filter (fun p => ¬ p.1 * p.2 ≤ D) ⊆
        (Finset.Icc (k + 1) D ×ˢ Finset.Icc 1 D) ∪ (Finset.Icc 1 D ×ˢ Finset.Icc (k + 1) D) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_union] at hp ⊢
      by_contra h
      push Not at h
      have h1 : p.1 ≤ k := by omega
      have h2 : p.2 ≤ k := by omega
      have hmul : p.1 * p.2 ≤ k * k := Nat.mul_le_mul h1 h2
      exact hp.2 hmul
    have hsum_tail : ∑ d ∈ Finset.Icc (k + 1) D, (1 : ℝ) / (d : ℝ) ^ 2 ≤ 1 / (k : ℝ) := by
      have h1 := sum_inv_sq_Icc_le (k + 1) D (by omega)
      have hcast : (((k + 1 : ℕ) : ℝ) - 1) = (k : ℝ) := by push_cast; ring
      rwa [hcast] at h1
    have hrect1 : ∑ p ∈ Finset.Icc (k + 1) D ×ˢ Finset.Icc 1 D,
        (1 : ℝ) / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2) ≤ 2 / (k : ℝ) := by
      calc ∑ p ∈ Finset.Icc (k + 1) D ×ˢ Finset.Icc 1 D, (1 : ℝ) / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2)
          = (∑ d ∈ Finset.Icc (k + 1) D, (1 : ℝ) / (d : ℝ) ^ 2) * Z_D := by
            dsimp only [Z_D]; rw [Finset.sum_mul_sum, ← Finset.sum_product']
            refine Finset.sum_congr rfl fun p _ => by ring
        _ ≤ (1 / (k : ℝ)) * 2 := mul_le_mul hsum_tail hZ_le2 hZ_pos.le (by positivity)
        _ = 2 / (k : ℝ) := by ring
    have hrect2 : ∑ p ∈ Finset.Icc 1 D ×ˢ Finset.Icc (k + 1) D,
        (1 : ℝ) / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2) ≤ 2 / (k : ℝ) := by
      calc ∑ p ∈ Finset.Icc 1 D ×ˢ Finset.Icc (k + 1) D, (1 : ℝ) / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2)
          = Z_D * (∑ m ∈ Finset.Icc (k + 1) D, (1 : ℝ) / (m : ℝ) ^ 2) := by
            dsimp only [Z_D]; rw [Finset.sum_mul_sum, ← Finset.sum_product']
            refine Finset.sum_congr rfl fun p _ => by ring
        _ ≤ 2 * (1 / (k : ℝ)) :=
            mul_le_mul hZ_le2 hsum_tail (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num)
        _ = 2 / (k : ℝ) := by ring
    calc |∑ p ∈ (Finset.Icc 1 D ×ˢ Finset.Icc 1 D).filter (fun p => ¬ p.1 * p.2 ≤ D),
          (ArithmeticFunction.moebius p.1 : ℝ) / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2)|
        ≤ ∑ p ∈ (Finset.Icc 1 D ×ˢ Finset.Icc 1 D).filter (fun p => ¬ p.1 * p.2 ≤ D),
          |(ArithmeticFunction.moebius p.1 : ℝ) / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ (Finset.Icc 1 D ×ˢ Finset.Icc 1 D).filter (fun p => ¬ p.1 * p.2 ≤ D),
          (1 : ℝ) / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun p _ => ?_
          rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2)]
          exact div_le_div_of_nonneg_right (abs_moebius_le_one p.1) (by positivity)
      _ ≤ ∑ p ∈ (Finset.Icc (k + 1) D ×ˢ Finset.Icc 1 D) ∪ (Finset.Icc 1 D ×ˢ Finset.Icc (k + 1) D),
          (1 : ℝ) / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ ∑ p ∈ Finset.Icc (k + 1) D ×ˢ Finset.Icc 1 D, (1 : ℝ) / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2) +
          ∑ p ∈ Finset.Icc 1 D ×ˢ Finset.Icc (k + 1) D, (1 : ℝ) / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2) := by
          have hu := Finset.sum_union_inter
            (s₁ := Finset.Icc (k + 1) D ×ˢ Finset.Icc 1 D)
            (s₂ := Finset.Icc 1 D ×ˢ Finset.Icc (k + 1) D)
            (f := fun p : ℕ × ℕ => (1 : ℝ) / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2))
          have hi : 0 ≤ ∑ p ∈ (Finset.Icc (k + 1) D ×ˢ Finset.Icc 1 D) ∩
              (Finset.Icc 1 D ×ˢ Finset.Icc (k + 1) D),
              (1 : ℝ) / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2) :=
            Finset.sum_nonneg fun _ _ => by positivity
          linarith
      _ ≤ 2 / (k : ℝ) + 2 / (k : ℝ) := add_le_add hrect1 hrect2
      _ = 4 / (k : ℝ) := by ring
  linarith [hmain, (abs_le.mp htail).1]

private theorem sum_moebius_cOddEven_lower :
    (0.2014 : ℝ) ≤ ∑ d ∈ Finset.Icc 1 (10 ^ 8), (ArithmeticFunction.moebius d : ℝ) * cOddEven d := by
  let D : ℕ := 10 ^ 8
  let Dh : ℕ := 5 * 10 ^ 7
  let Ds : ℕ := 10 ^ 4
  let Z_D : ℝ := ∑ k ∈ Finset.Icc 1 D, (1 : ℝ) / (k : ℝ) ^ 2
  let S_D : ℝ := ∑ d ∈ Finset.Icc 1 D, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2
  let O_fn : ℕ → ℝ := fun M =>
    ∑ d ∈ (Finset.Icc 1 M).filter (fun d => d % 2 = 1),
      (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2
  let C_D : ℝ := ∑ d ∈ Finset.Icc 1 D, (ArithmeticFunction.moebius d : ℝ) * cOddEven d
  have hZ_pos : 0 < Z_D := by
    have h1 : (1 : ℝ) ≤ Z_D := by
      calc (1 : ℝ) = (1 : ℝ) / ((1 : ℕ) : ℝ) ^ 2 := by norm_num
        _ ≤ ∑ k ∈ Finset.Icc 1 D, (1 : ℝ) / (k : ℝ) ^ 2 :=
            Finset.single_le_sum (f := fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ 2)
              (fun _ _ => by positivity) (Finset.mem_Icc.mpr ⟨le_rfl, by dsimp only [D]; norm_num⟩)
    linarith
  have hZ_le : Z_D ≤ Real.pi ^ 2 / 6 := by
    have hsum := hasSum_zeta_two
    calc Z_D ≤ ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2 :=
          hsum.summable.sum_le_tsum (Finset.Icc 1 D) (fun _ _ => by positivity)
      _ = Real.pi ^ 2 / 6 := hsum.tsum_eq
  have hSZ : 1 - 4 / (Ds : ℝ) ≤ S_D * Z_D := by
    have hDD : Ds * Ds = D := by dsimp only [Ds, D]; norm_num
    have h1 := sum_moebius_mul_zeta_lower Ds (by dsimp only [Ds]; norm_num)
    simpa only [hDD] using h1
  have heven : ∑ d ∈ (Finset.Icc 1 D).filter (fun d => ¬ d % 2 = 1),
      (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 = -(1 / 4 : ℝ) * O_fn Dh := by
    have hsplit : ∑ d ∈ (Finset.Icc 1 D).filter (fun d => ¬ d % 2 = 1),
        (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 =
        ∑ m ∈ Finset.Icc 1 Dh, (ArithmeticFunction.moebius (2 * m) : ℝ) / ((2 * m : ℕ) : ℝ) ^ 2 := by
      refine Finset.sum_bij (fun d _ => d / 2) ?_ ?_ ?_ ?_
      · intro d hd; simp only [Finset.mem_filter, Finset.mem_Icc] at hd ⊢; dsimp only [D, Dh] at hd ⊢; omega
      · intro d₁ h₁ d₂ h₂ heq; simp only [Finset.mem_filter] at h₁ h₂; omega
      · intro m hm; simp only [Finset.mem_Icc] at hm
        refine ⟨2 * m, ?_, by omega⟩
        simp only [Finset.mem_filter, Finset.mem_Icc]; dsimp only [D, Dh] at hm ⊢; omega
      · intro d hd; simp only [Finset.mem_filter] at hd
        have heq : 2 * (d / 2) = d := by omega
        rw [heq]
    rw [hsplit, ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 Dh) (fun m => m % 2 = 1)]
    have hzero : ∑ m ∈ (Finset.Icc 1 Dh).filter (fun m => ¬ m % 2 = 1),
        (ArithmeticFunction.moebius (2 * m) : ℝ) / ((2 * m : ℕ) : ℝ) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun m hm => ?_
      simp only [Finset.mem_filter] at hm
      have hnsq : ¬ Squarefree (2 * m) := by
        intro hsq
        have h4 : 2 * 2 ∣ 2 * m := ⟨m / 2, by omega⟩
        exact absurd (hsq 2 h4) (by decide)
      rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]; simp
    rw [hzero, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    simp only [Finset.mem_filter] at hm
    have hcop : Nat.Coprime 2 m := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
    have hmu : ArithmeticFunction.moebius (2 * m) = -ArithmeticFunction.moebius m := by
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
        ArithmeticFunction.moebius_apply_prime Nat.prime_two]
      ring
    rw [hmu]
    push_cast; ring
  have hS_eq : S_D = O_fn D - (1 / 4 : ℝ) * O_fn Dh := by
    dsimp only [S_D, O_fn]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 D) (fun d => d % 2 = 1), heven]
    ring
  have hC_eq : C_D = (1 / 2 : ℝ) * O_fn D - (1 / 4 : ℝ) * O_fn Dh := by
    dsimp only [C_D]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 D) (fun d => d % 2 = 1)]
    have h1 : ∑ d ∈ (Finset.Icc 1 D).filter (fun d => d % 2 = 1),
        (ArithmeticFunction.moebius d : ℝ) * cOddEven d = (1 / 2 : ℝ) * O_fn D := by
      dsimp only [O_fn]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hodd := (Finset.mem_filter.mp hd).2
      simp only [cOddEven, hodd, ↓reduceIte]; ring
    have h2 : ∑ d ∈ (Finset.Icc 1 D).filter (fun d => ¬ d % 2 = 1),
        (ArithmeticFunction.moebius d : ℝ) * cOddEven d = -(1 / 4 : ℝ) * O_fn Dh := by
      rw [← heven]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hev := (Finset.mem_filter.mp hd).2
      simp only [cOddEven, hev, ↓reduceIte]; ring
    rw [h1, h2]; ring
  have hO_diff : |O_fn D - O_fn Dh| ≤ 1 / (Dh : ℝ) := by
    have hsub : (Finset.Icc 1 Dh).filter (fun d => d % 2 = 1) ⊆
        (Finset.Icc 1 D).filter (fun d => d % 2 = 1) := by
      intro d hd; simp only [Finset.mem_filter, Finset.mem_Icc] at hd ⊢; dsimp only [D, Dh] at hd ⊢; omega
    have hsdiff : ((Finset.Icc 1 D).filter (fun d => d % 2 = 1)) \
        ((Finset.Icc 1 Dh).filter (fun d => d % 2 = 1)) ⊆ Finset.Icc (Dh + 1) D := by
      intro d hd
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc] at hd ⊢
      omega
    have heq : O_fn D - O_fn Dh = ∑ d ∈ ((Finset.Icc 1 D).filter (fun d => d % 2 = 1)) \
        ((Finset.Icc 1 Dh).filter (fun d => d % 2 = 1)),
        (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 := by
      dsimp only [O_fn]
      rw [← Finset.sum_sdiff hsub]; ring
    rw [heq]
    calc |∑ d ∈ ((Finset.Icc 1 D).filter (fun d => d % 2 = 1)) \
            ((Finset.Icc 1 Dh).filter (fun d => d % 2 = 1)),
          (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2|
        ≤ ∑ d ∈ ((Finset.Icc 1 D).filter (fun d => d % 2 = 1)) \
            ((Finset.Icc 1 Dh).filter (fun d => d % 2 = 1)),
          |(ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ ((Finset.Icc 1 D).filter (fun d => d % 2 = 1)) \
            ((Finset.Icc 1 Dh).filter (fun d => d % 2 = 1)),
          (1 : ℝ) / (d : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun d _ => ?_
          rw [abs_div, abs_of_nonneg (sq_nonneg (d : ℝ))]
          exact div_le_div_of_nonneg_right (abs_moebius_le_one d) (sq_nonneg _)
      _ ≤ ∑ d ∈ Finset.Icc (Dh + 1) D, (1 : ℝ) / (d : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsdiff fun _ _ _ => by positivity
      _ ≤ 1 / (((Dh + 1 : ℕ) : ℝ) - 1) := sum_inv_sq_Icc_le (Dh + 1) D (by dsimp only [Dh]; norm_num)
      _ = 1 / (Dh : ℝ) := by push_cast; ring
  have hS_lower : (1 - 4 / (Ds : ℝ)) / (Real.pi ^ 2 / 6) ≤ S_D := by
    have hnum_pos : 0 < 1 - 4 / (Ds : ℝ) := by dsimp only [Ds]; norm_num
    have hS_pos : 0 < S_D := by nlinarith
    calc (1 - 4 / (Ds : ℝ)) / (Real.pi ^ 2 / 6)
        ≤ (1 - 4 / (Ds : ℝ)) / Z_D := div_le_div_of_nonneg_left hnum_pos.le hZ_pos hZ_le
      _ ≤ S_D := (div_le_iff₀ hZ_pos).mpr hSZ
  have hC_rel : C_D = (1 / 3 : ℝ) * S_D + (1 / 6 : ℝ) * (O_fn D - O_fn Dh) := by
    rw [hC_eq, hS_eq]; ring
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi_sq_lt : Real.pi ^ 2 < 3.15 ^ 2 := by nlinarith [Real.pi_pos]
  have h1 : (0.20145 : ℝ) ≤ (1 / 3 : ℝ) * ((1 - 4 / (Ds : ℝ)) / (Real.pi ^ 2 / 6)) := by
    have hnum : (0 : ℝ) < 1 - 4 / (Ds : ℝ) := by dsimp only [Ds]; norm_num
    have hpi6 : (0 : ℝ) < Real.pi ^ 2 / 6 := by positivity
    rw [show (1 / 3 : ℝ) * ((1 - 4 / (Ds : ℝ)) / (Real.pi ^ 2 / 6)) =
        (2 * (1 - 4 / (Ds : ℝ))) / Real.pi ^ 2 by ring, le_div_iff₀ (sq_pos_of_pos Real.pi_pos)]
    dsimp only [Ds]
    nlinarith
  have h2 : (1 / 6 : ℝ) * (1 / (Dh : ℝ)) ≤ 0.00001 := by dsimp only [Dh]; norm_num
  have h3 : -(1 / (Dh : ℝ)) ≤ O_fn D - O_fn Dh := (abs_le.mp hO_diff).1
  change (0.2014 : ℝ) ≤ C_D
  linarith

private theorem sum_divWeightSum_tail_le (Υ : Sec3.SmoothWeight) (P : Sec3.CircleParams) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∑ u ∈ Finset.Icc ⌈P.U (N : ℝ)⌉₊ ⌊2 * Sec3.paramX (N : ℝ)⌋₊,
        divWeightSum Υ (Sec3.paramX (N : ℝ)) u ≤
      9 * Sec3.paramX (N : ℝ) ^ 2 / P.U (N : ℝ) := by
  obtain ⟨h₀, hh₀, hriem⟩ := divWeightSum_le_riemann Υ
  obtain ⟨M, hM0, htriv⟩ := divWeightSum_le_trivial Υ
  let uExp : ℝ := (Sec3.delta - P.Θ₁) * P.η₀ ^ 2 / 200000
  have huExp_pos : 0 < uExp := by
    have h1 : 0 < Sec3.delta - P.Θ₁ := sub_pos.mpr P.Θ₁_lt_delta
    have h2 : 0 < P.η₀ ^ 2 := sq_pos_of_pos P.η₀_pos
    positivity
  have huExp_lt : uExp < 1 / 200000 := by
    have h1 : Sec3.delta - P.Θ₁ < 1 := by linarith [Sec3.delta_lt_two, P.one_lt_Θ₁]
    have h2 : P.η₀ ^ 2 < 1 := by nlinarith [P.η₀_pos, P.η₀_lt_one]
    dsimp only [uExp]; nlinarith [sq_pos_of_pos P.η₀_pos]
  let diffExp : ℝ := (99 : ℝ) / 400 - uExp
  have hdiff_pos : 0 < diffExp := by dsimp only [diffExp]; linarith
  let B₁ : ℕ := ⌈(2 : ℝ) ^ (1 / uExp)⌉₊
  let B₂ : ℕ := ⌈(max 2 (1 / h₀)) ^ ((400 : ℝ) / 99)⌉₊
  let B₃ : ℕ := ⌈(98 * M ^ 2 + 1) ^ (1 / diffExp)⌉₊
  let N₀ : ℕ := max 1 (max B₁ (max B₂ B₃))
  refine ⟨N₀, le_max_left _ _, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  let X : ℝ := Sec3.paramX (N : ℝ)
  let U : ℝ := P.U (N : ℝ)
  have hX_pos : 0 < X := Real.rpow_pos_of_pos hN_pos _
  have hU_eq : U = (N : ℝ) ^ uExp := by
    dsimp only [U, uExp]
    unfold Sec3.CircleParams.U Sec3.CircleParams.Q₀ Sec3.paramT
    rw [← Real.rpow_mul hN_pos.le, ← Real.rpow_mul hN_pos.le]
    congr 1; ring
  have hsqrtX_eq : Real.sqrt X = (N : ℝ) ^ ((99 : ℝ) / 400) := by
    rw [Real.sqrt_eq_rpow]
    dsimp only [X]; unfold Sec3.paramX
    rw [← Real.rpow_mul hN_pos.le]; norm_num
  have hU_ge2 : 2 ≤ U := by
    have hNB : (2 : ℝ) ^ (1 / uExp) ≤ (N : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN)
    rw [hU_eq]
    calc (2 : ℝ) = ((2 : ℝ) ^ (1 / uExp)) ^ uExp := by
          rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel huExp_pos.ne',
            Real.rpow_one]
      _ ≤ (N : ℝ) ^ uExp := Real.rpow_le_rpow (by positivity) hNB huExp_pos.le
  have hU_pos : 0 < U := by linarith
  have hsqrtX_ge : max 2 (1 / h₀) ≤ Real.sqrt X := by
    have hB2_le : B₂ ≤ N := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hN
    have hNB : (max 2 (1 / h₀)) ^ ((400 : ℝ) / 99) ≤ (N : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast hB2_le)
    rw [hsqrtX_eq]
    calc max 2 (1 / h₀) = ((max 2 (1 / h₀)) ^ ((400 : ℝ) / 99)) ^ ((99 : ℝ) / 400) := by
          rw [← Real.rpow_mul (by positivity)]; norm_num
      _ ≤ (N : ℝ) ^ ((99 : ℝ) / 400) := Real.rpow_le_rpow (by positivity) hNB (by norm_num)
  have hsqrtX_ge2 : 2 ≤ Real.sqrt X := le_trans (le_max_left _ _) hsqrtX_ge
  have h1_sqrtX_le_h0 : 1 / Real.sqrt X ≤ h₀ := by
    have h1 : 1 / h₀ ≤ Real.sqrt X := le_trans (le_max_right _ _) hsqrtX_ge
    rw [div_le_iff₀ (by linarith : 0 < Real.sqrt X)]
    have := (div_le_iff₀ hh₀).mp h1
    linarith
  have hM_ratio : 98 * M ^ 2 / Real.sqrt X ≤ 1 / U := by
    have hB3_le : B₃ ≤ N := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hN
    have hNB : (98 * M ^ 2 + 1) ^ (1 / diffExp) ≤ (N : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast hB3_le)
    have hpow : 98 * M ^ 2 + 1 ≤ (N : ℝ) ^ diffExp := by
      calc 98 * M ^ 2 + 1 = ((98 * M ^ 2 + 1) ^ (1 / diffExp)) ^ diffExp := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hdiff_pos.ne', Real.rpow_one]
        _ ≤ (N : ℝ) ^ diffExp := Real.rpow_le_rpow (by positivity) hNB hdiff_pos.le
    have hrat : Real.sqrt X / U = (N : ℝ) ^ diffExp := by
      rw [hsqrtX_eq, hU_eq, ← Real.rpow_sub hN_pos]
    rw [div_le_div_iff₀ (by linarith : 0 < Real.sqrt X) hU_pos]
    have hge : 98 * M ^ 2 * U ≤ Real.sqrt X := by
      have := (le_div_iff₀ hU_pos).mp (by linarith : 98 * M ^ 2 ≤ Real.sqrt X / U)
      linarith
    linarith
  let K : ℕ := ⌊Real.sqrt X⌋₊
  have hK_ge2 : 2 ≤ K := Nat.le_floor (by exact_mod_cast hsqrtX_ge2)
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hK_le : (K : ℝ) ≤ Real.sqrt X := Nat.floor_le (Real.sqrt_nonneg X)
  have hK_gt : Real.sqrt X / 2 ≤ (K : ℝ) := by
    have hlt : Real.sqrt X < (K : ℝ) + 1 := Nat.lt_floor_add_one _
    have h1 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge2
    linarith
  let A : Finset ℕ := Finset.Icc ⌈U⌉₊ ⌊2 * X⌋₊
  have hsplit : A ⊆ Finset.Icc ⌈U⌉₊ K ∪ Finset.Icc (K + 1) ⌊2 * X⌋₊ := by
    intro u hu
    simp only [A, Finset.mem_Icc, Finset.mem_union] at hu ⊢
    omega
  have hceilU_ge2 : 2 ≤ ⌈U⌉₊ := by
    have : (2 : ℝ) ≤ (⌈U⌉₊ : ℝ) := le_trans hU_ge2 (Nat.le_ceil U)
    exact_mod_cast this
  have hpart1 : ∑ u ∈ Finset.Icc ⌈U⌉₊ K, divWeightSum Υ X u ≤ 8 * X ^ 2 / U := by
    calc ∑ u ∈ Finset.Icc ⌈U⌉₊ K, divWeightSum Υ X u
        ≤ ∑ u ∈ Finset.Icc ⌈U⌉₊ K, 4 * X ^ 2 / (u : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun u hu => ?_
          rw [Finset.mem_Icc] at hu
          have hu1 : 1 ≤ u := by omega
          have huX : (u : ℝ) / X ≤ h₀ := by
            have hu_le : (u : ℝ) ≤ Real.sqrt X := le_trans (by exact_mod_cast hu.2) hK_le
            have h1 : (u : ℝ) / X ≤ Real.sqrt X / X := div_le_div_of_nonneg_right hu_le hX_pos.le
            have h2 : Real.sqrt X / X = 1 / Real.sqrt X := by
              rw [div_eq_div_iff hX_pos.ne' (by linarith : Real.sqrt X ≠ 0)]
              rw [one_mul, Real.mul_self_sqrt hX_pos.le]
            linarith
          exact hriem hX_pos hu1 huX
      _ = 4 * X ^ 2 * ∑ u ∈ Finset.Icc ⌈U⌉₊ K, (1 : ℝ) / (u : ℝ) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by ring
      _ ≤ 4 * X ^ 2 * (1 / ((⌈U⌉₊ : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le ⌈U⌉₊ K hceilU_ge2) (by positivity)
      _ ≤ 4 * X ^ 2 * (2 / U) := by
          have hsub : U / 2 ≤ (⌈U⌉₊ : ℝ) - 1 := by linarith [Nat.le_ceil U]
          have hinv : 1 / ((⌈U⌉₊ : ℝ) - 1) ≤ 2 / U := by
            rw [div_le_div_iff₀ (by linarith) hU_pos]; linarith
          exact mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = 8 * X ^ 2 / U := by ring
  have hpart2 : ∑ u ∈ Finset.Icc (K + 1) ⌊2 * X⌋₊, divWeightSum Υ X u ≤ X ^ 2 / U := by
    calc ∑ u ∈ Finset.Icc (K + 1) ⌊2 * X⌋₊, divWeightSum Υ X u
        ≤ ∑ u ∈ Finset.Icc (K + 1) ⌊2 * X⌋₊, 49 * M ^ 2 * X ^ 2 / (u : ℝ) ^ 2 :=
          Finset.sum_le_sum fun u hu => htriv hX_pos (by rw [Finset.mem_Icc] at hu; omega)
      _ = 49 * M ^ 2 * X ^ 2 * ∑ u ∈ Finset.Icc (K + 1) ⌊2 * X⌋₊, (1 : ℝ) / (u : ℝ) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by ring
      _ ≤ 49 * M ^ 2 * X ^ 2 * (1 / (((K + 1 : ℕ) : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le (K + 1) ⌊2 * X⌋₊ (by omega)) (by positivity)
      _ = 49 * M ^ 2 * X ^ 2 / (K : ℝ) := by push_cast; ring
      _ ≤ 98 * M ^ 2 * X ^ 2 / Real.sqrt X := by
          rw [div_le_div_iff₀ hK_pos (by linarith : 0 < Real.sqrt X)]
          have hnonneg : 0 ≤ 49 * M ^ 2 * X ^ 2 := by positivity
          nlinarith
      _ = X ^ 2 * (98 * M ^ 2 / Real.sqrt X) := by ring
      _ ≤ X ^ 2 * (1 / U) := mul_le_mul_of_nonneg_left hM_ratio (sq_nonneg X)
      _ = X ^ 2 / U := by ring
  calc ∑ u ∈ A, divWeightSum Υ X u
      ≤ ∑ u ∈ Finset.Icc ⌈U⌉₊ K ∪ Finset.Icc (K + 1) ⌊2 * X⌋₊, divWeightSum Υ X u :=
        Finset.sum_le_sum_of_subset_of_nonneg hsplit fun _ _ _ => divWeightSum_nonneg Υ X _
    _ ≤ ∑ u ∈ Finset.Icc ⌈U⌉₊ K, divWeightSum Υ X u +
        ∑ u ∈ Finset.Icc (K + 1) ⌊2 * X⌋₊, divWeightSum Υ X u := by
        have hu := Finset.sum_union_inter
          (s₁ := Finset.Icc ⌈U⌉₊ K) (s₂ := Finset.Icc (K + 1) ⌊2 * X⌋₊)
          (f := fun u => divWeightSum Υ X u)
        have hi : 0 ≤ ∑ u ∈ Finset.Icc ⌈U⌉₊ K ∩ Finset.Icc (K + 1) ⌊2 * X⌋₊, divWeightSum Υ X u :=
          Finset.sum_nonneg fun _ _ => divWeightSum_nonneg Υ X _
        linarith
    _ ≤ 8 * X ^ 2 / U + X ^ 2 / U := add_le_add hpart1 hpart2
    _ = 9 * X ^ 2 / U := by ring

private theorem abs_mul_sub_one_le {a b : ℝ} (ha : |a - 1| ≤ 0.0001) (hb : |b - 1| ≤ 0.0001) :
    |a * b - 1| ≤ 0.0003 := by
  have ha1 := abs_le.mp ha
  have hb1 := abs_le.mp hb
  rw [abs_le]; constructor <;> nlinarith

end Sec6bWeightHelpers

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
  obtain ⟨L, hL0, hL⟩ := sw_step_abs_sub_le Υ
  obtain ⟨h₀, hh₀, hriem⟩ := divWeightSum_le_riemann Υ
  obtain ⟨M, hM0, htriv⟩ := divWeightSum_le_trivial Υ
  let D : ℕ := 10 ^ 8
  let X₀ : ℝ := max (max ((D : ℝ) ^ 2) (1 / h₀ ^ 2))
    (max (10 ^ 5 * (L + 1) * (D : ℝ)) ((2 * 10 ^ 5 * (M ^ 2 + 1)) ^ 2))
  have hX₀_pos : 0 < X₀ := lt_of_lt_of_le (by positivity : (0 : ℝ) < (D : ℝ) ^ 2)
    (le_trans (le_max_left _ _) (le_max_left _ _))
  let N₀ : ℕ := max 1 ⌈X₀ ^ ((200 : ℝ) / 99)⌉₊
  refine ⟨N₀, le_max_left _ _, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  let X : ℝ := Sec3.paramX (N : ℝ)
  have hX_pos : 0 < X := Real.rpow_pos_of_pos hN_pos _
  have hX_ge : X₀ ≤ X := by
    have hNge : X₀ ^ ((200 : ℝ) / 99) ≤ (N : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hN)
    calc X₀ = (X₀ ^ ((200 : ℝ) / 99)) ^ ((99 : ℝ) / 200) := by
          rw [← Real.rpow_mul hX₀_pos.le]; norm_num
      _ ≤ (N : ℝ) ^ ((99 : ℝ) / 200) := Real.rpow_le_rpow (by positivity) hNge (by norm_num)
  have hX_D2 : (D : ℝ) ^ 2 ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX_ge
  have hX_h0 : 1 / h₀ ^ 2 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX_ge
  have hX_LD : 10 ^ 5 * (L + 1) * (D : ℝ) ≤ X :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX_ge
  have hX_M : (2 * 10 ^ 5 * (M ^ 2 + 1)) ^ 2 ≤ X :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hX_ge
  have hsqrtX_D : (D : ℝ) ≤ Real.sqrt X := by
    rw [← Real.sqrt_sq (Nat.cast_nonneg D)]
    exact Real.sqrt_le_sqrt hX_D2
  have hsqrtX_h0 : 1 / h₀ ≤ Real.sqrt X := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / h₀), one_div_pow]
    exact Real.sqrt_le_sqrt hX_h0
  have hsqrtX_M : 2 * 10 ^ 5 * (M ^ 2 + 1) ≤ Real.sqrt X := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * 10 ^ 5 * (M ^ 2 + 1))]
    exact Real.sqrt_le_sqrt hX_M
  let K : ℕ := ⌊Real.sqrt X⌋₊
  have hD_le_K : D ≤ K := Nat.le_floor (by exact_mod_cast hsqrtX_D)
  have hK_le_2X : K ≤ ⌊2 * X⌋₊ := by
    apply Nat.floor_mono
    have h1 : (1 : ℝ) ≤ Real.sqrt X := le_trans (by dsimp only [D]; norm_num) hsqrtX_D
    have hsq : Real.sqrt X ≤ Real.sqrt X * Real.sqrt X := by nlinarith
    rw [Real.mul_self_sqrt hX_pos.le] at hsq
    linarith
  have hK_le : (K : ℝ) ≤ Real.sqrt X := Nat.floor_le (Real.sqrt_nonneg X)
  have hK_ge_half : Real.sqrt X / 2 ≤ (K : ℝ) := by
    have hlt : Real.sqrt X < (K : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : (2 : ℝ) ≤ (K : ℝ) := by
      have h2D : 2 ≤ D := by dsimp only [D]; norm_num
      have : 2 ≤ K := le_trans h2D hD_le_K
      exact_mod_cast this
    linarith
  rw [coprime_sum_eq_sum_moebius_divWeightSum Υ hX_pos]
  have hIcc_split : Finset.Icc 1 ⌊2 * X⌋₊ =
      Finset.Icc 1 D ∪ (Finset.Icc (D + 1) K ∪ Finset.Icc (K + 1) ⌊2 * X⌋₊) := by
    ext d; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj1 : Disjoint (Finset.Icc 1 D) (Finset.Icc (D + 1) K ∪ Finset.Icc (K + 1) ⌊2 * X⌋₊) := by
    rw [Finset.disjoint_left]
    intro d hd1 hd2
    simp only [Finset.mem_Icc, Finset.mem_union] at hd1 hd2
    omega
  have hdisj2 : Disjoint (Finset.Icc (D + 1) K) (Finset.Icc (K + 1) ⌊2 * X⌋₊) := by
    rw [Finset.disjoint_left]
    intro d hd1 hd2
    simp only [Finset.mem_Icc] at hd1 hd2
    omega
  rw [hIcc_split, Finset.sum_union hdisj1, Finset.sum_union hdisj2]
  -- Main range 1 ≤ d ≤ D
  have hmain_err : |∑ d ∈ Finset.Icc 1 D, (ArithmeticFunction.moebius d : ℝ) *
      (divWeightSum Υ X d - X ^ 2 * cOddEven d)| ≤ 0.0006 * X ^ 2 := by
    have hpt : ∀ d ∈ Finset.Icc 1 D,
        |divWeightSum Υ X d - X ^ 2 * cOddEven d| ≤ 0.0003 * X ^ 2 / (d : ℝ) ^ 2 := by
      intro d hd
      rw [Finset.mem_Icc] at hd
      have hd1 : 1 ≤ d := hd.1
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      have hd_leD : (d : ℝ) ≤ (D : ℝ) := by exact_mod_cast hd.2
      have h2dX_le : 2 * (d : ℝ) / X ≤ 1 := by
        rw [div_le_one hX_pos]
        have h1 : (2 : ℝ) * (d : ℝ) ≤ 10 ^ 5 * (L + 1) * (D : ℝ) := by
          nlinarith only [hL0, hd_pos, hd_leD]
        linarith only [h1, hX_LD]
      have hdX_le : (d : ℝ) / X ≤ 1 := by
        have h2' : 2 * ((d : ℝ) / X) ≤ 1 := by simpa only [mul_div_assoc] using h2dX_le
        linarith only [h2', div_pos hd_pos hX_pos]
      have h5L_2d : 5 * L * (2 * (d : ℝ) / X) ≤ 0.0001 := by
        have hnum : 10 * L * (d : ℝ) ≤ 0.0001 * X := by
          have h1 : 10 ^ 5 * L * (d : ℝ) ≤ 10 ^ 5 * (L + 1) * (D : ℝ) := by
            nlinarith only [hL0, hd_pos, hd_leD]
          linarith only [h1, hX_LD]
        rw [show 5 * L * (2 * (d : ℝ) / X) = 10 * L * (d : ℝ) / X by ring, div_le_iff₀ hX_pos]
        exact hnum
      have h5L_d : 5 * L * ((d : ℝ) / X) ≤ 0.0001 := by
        have h2' : 2 * (5 * L * ((d : ℝ) / X)) ≤ 0.0001 := by
          have heq : 2 * (5 * L * ((d : ℝ) / X)) = 5 * L * (2 * (d : ℝ) / X) := by ring
          linarith only [heq, h5L_2d]
        have h0 : 0 ≤ 5 * L * ((d : ℝ) / X) := by positivity
        linarith only [h2', h0]
      have hB := hL ((d : ℝ) / X) (div_pos hd_pos hX_pos) hdX_le
      have hB_err : |((d : ℝ) / X) * (∑ᶠ l : ℤ, Υ (((d : ℝ) / X) * (l : ℝ))) - 1| ≤ 0.0001 :=
        le_trans hB h5L_d
      rw [divWeightSum_eq_prod Υ hX_pos hd1]
      dsimp only [cOddEven]
      split_ifs with hodd
      · have hA := hL (2 * (d : ℝ) / X) (div_pos (by positivity) hX_pos) h2dX_le
        have hA_err : |(2 * (d : ℝ) / X) * (∑ᶠ k : ℤ, Υ ((2 * (d : ℝ) / X) * (k : ℝ))) - 1| ≤ 0.0001 :=
          le_trans hA h5L_2d
        let a := (2 * (d : ℝ) / X) * (∑ᶠ k : ℤ, Υ ((2 * (d : ℝ) / X) * (k : ℝ)))
        let b := ((d : ℝ) / X) * (∑ᶠ l : ℤ, Υ (((d : ℝ) / X) * (l : ℝ)))
        have hprod_eq : (∑ᶠ k : ℤ, Υ ((2 * (d : ℝ) / X) * (k : ℝ))) *
            (∑ᶠ l : ℤ, Υ (((d : ℝ) / X) * (l : ℝ))) - X ^ 2 * (1 / (2 * (d : ℝ) ^ 2)) =
            (X ^ 2 / (2 * (d : ℝ) ^ 2)) * (a * b - 1) := by
          dsimp only [a, b]; field_simp [hX_pos.ne', hd_pos.ne']
        have hab_err : |a * b - 1| ≤ 0.0003 := abs_mul_sub_one_le hA_err hB_err
        rw [hprod_eq, abs_mul, abs_of_nonneg (by positivity)]
        calc (X ^ 2 / (2 * (d : ℝ) ^ 2)) * |a * b - 1|
            ≤ (X ^ 2 / (2 * (d : ℝ) ^ 2)) * 0.0003 :=
              mul_le_mul_of_nonneg_left hab_err (by positivity)
          _ ≤ 0.0003 * X ^ 2 / (d : ℝ) ^ 2 := by
              have heq : (X ^ 2 / (2 * (d : ℝ) ^ 2)) * 0.0003 = (0.0003 * X ^ 2 / (d : ℝ) ^ 2) / 2 := by ring
              have hnonneg : 0 ≤ 0.0003 * X ^ 2 / (d : ℝ) ^ 2 := by positivity
              linarith only [heq, hnonneg]
      · let b := ((d : ℝ) / X) * (∑ᶠ l : ℤ, Υ (((d : ℝ) / X) * (l : ℝ)))
        have hprod_eq : (∑ᶠ l : ℤ, Υ (((d : ℝ) / X) * (l : ℝ))) *
            (∑ᶠ l : ℤ, Υ (((d : ℝ) / X) * (l : ℝ))) - X ^ 2 * (1 / (d : ℝ) ^ 2) =
            (X ^ 2 / (d : ℝ) ^ 2) * (b * b - 1) := by
          dsimp only [b]; field_simp [hX_pos.ne', hd_pos.ne']
        have hbb_err : |b * b - 1| ≤ 0.0003 := abs_mul_sub_one_le hB_err hB_err
        rw [hprod_eq, abs_mul, abs_of_nonneg (by positivity)]
        calc (X ^ 2 / (d : ℝ) ^ 2) * |b * b - 1|
            ≤ (X ^ 2 / (d : ℝ) ^ 2) * 0.0003 :=
              mul_le_mul_of_nonneg_left hbb_err (by positivity)
          _ = 0.0003 * X ^ 2 / (d : ℝ) ^ 2 := by ring
    have hZ_D_le2 : ∑ d ∈ Finset.Icc 1 D, (1 : ℝ) / (d : ℝ) ^ 2 ≤ 2 := by
      have hsub : Finset.Icc 1 D ⊆ Finset.Ico 1 (D + 1) := by
        intro d hd; rw [Finset.mem_Icc] at hd; rw [Finset.mem_Ico]; omega
      exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
        (sum_inv_sq_Ico_le_two (D + 1))
    calc |∑ d ∈ Finset.Icc 1 D, (ArithmeticFunction.moebius d : ℝ) *
            (divWeightSum Υ X d - X ^ 2 * cOddEven d)|
        ≤ ∑ d ∈ Finset.Icc 1 D, |(ArithmeticFunction.moebius d : ℝ) *
            (divWeightSum Υ X d - X ^ 2 * cOddEven d)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ Finset.Icc 1 D, 0.0003 * X ^ 2 / (d : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun d hd => ?_
          rw [abs_mul]
          calc |(ArithmeticFunction.moebius d : ℝ)| * |divWeightSum Υ X d - X ^ 2 * cOddEven d|
              ≤ 1 * (0.0003 * X ^ 2 / (d : ℝ) ^ 2) :=
                mul_le_mul (abs_moebius_le_one d) (hpt d hd) (abs_nonneg _) zero_le_one
            _ = 0.0003 * X ^ 2 / (d : ℝ) ^ 2 := one_mul _
      _ = 0.0003 * X ^ 2 * ∑ d ∈ Finset.Icc 1 D, (1 : ℝ) / (d : ℝ) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by ring
      _ ≤ 0.0003 * X ^ 2 * 2 := mul_le_mul_of_nonneg_left hZ_D_le2 (by positivity)
      _ = 0.0006 * X ^ 2 := by ring
  have hmain_lo : 0.2008 * X ^ 2 ≤ ∑ d ∈ Finset.Icc 1 D,
      (ArithmeticFunction.moebius d : ℝ) * divWeightSum Υ X d := by
    have hsplit_eq : (∑ d ∈ Finset.Icc 1 D, (ArithmeticFunction.moebius d : ℝ) * divWeightSum Υ X d) -
        X ^ 2 * (∑ d ∈ Finset.Icc 1 D, (ArithmeticFunction.moebius d : ℝ) * cOddEven d) =
        ∑ d ∈ Finset.Icc 1 D, (ArithmeticFunction.moebius d : ℝ) *
          (divWeightSum Υ X d - X ^ 2 * cOddEven d) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ => by ring
    have hC : (0.2014 : ℝ) ≤ ∑ d ∈ Finset.Icc 1 D, (ArithmeticFunction.moebius d : ℝ) * cOddEven d :=
      sum_moebius_cOddEven_lower
    have hC_mul : 0.2014 * X ^ 2 ≤
        X ^ 2 * ∑ d ∈ Finset.Icc 1 D, (ArithmeticFunction.moebius d : ℝ) * cOddEven d := by
      have := mul_le_mul_of_nonneg_left hC (sq_nonneg X)
      linarith only [this]
    have h1 := (abs_le.mp hmain_err).1
    calc (0.2008 : ℝ) * X ^ 2
        = 0.2014 * X ^ 2 + -(0.0006 * X ^ 2) := by ring
      _ ≤ X ^ 2 * (∑ d ∈ Finset.Icc 1 D, (ArithmeticFunction.moebius d : ℝ) * cOddEven d) +
            ∑ d ∈ Finset.Icc 1 D, (ArithmeticFunction.moebius d : ℝ) *
              (divWeightSum Υ X d - X ^ 2 * cOddEven d) := add_le_add hC_mul h1
      _ = ∑ d ∈ Finset.Icc 1 D, (ArithmeticFunction.moebius d : ℝ) * divWeightSum Υ X d := by
          rw [← hsplit_eq]; ring
  -- Middle range D + 1 ≤ d ≤ K
  have hmid_err : |∑ d ∈ Finset.Icc (D + 1) K,
      (ArithmeticFunction.moebius d : ℝ) * divWeightSum Υ X d| ≤ 0.0001 * X ^ 2 := by
    have h1_sqrtX_le_h0 : 1 / Real.sqrt X ≤ h₀ := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hX_pos)]
      have := (div_le_iff₀ hh₀).mp hsqrtX_h0
      linarith
    calc |∑ d ∈ Finset.Icc (D + 1) K, (ArithmeticFunction.moebius d : ℝ) * divWeightSum Υ X d|
        ≤ ∑ d ∈ Finset.Icc (D + 1) K, |(ArithmeticFunction.moebius d : ℝ) * divWeightSum Υ X d| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ Finset.Icc (D + 1) K, 4 * X ^ 2 / (d : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun d hd => ?_
          rw [Finset.mem_Icc] at hd
          rw [abs_mul, abs_of_nonneg (divWeightSum_nonneg Υ X d)]
          have hdX : (d : ℝ) / X ≤ h₀ := by
            have hd_le : (d : ℝ) ≤ Real.sqrt X := le_trans (by exact_mod_cast hd.2) hK_le
            have h1 : (d : ℝ) / X ≤ Real.sqrt X / X := div_le_div_of_nonneg_right hd_le hX_pos.le
            have h2 : Real.sqrt X / X = 1 / Real.sqrt X := by
              rw [div_eq_div_iff hX_pos.ne' (Real.sqrt_pos.mpr hX_pos).ne', one_mul,
                Real.mul_self_sqrt hX_pos.le]
            linarith
          calc |(ArithmeticFunction.moebius d : ℝ)| * divWeightSum Υ X d
              ≤ 1 * (4 * X ^ 2 / (d : ℝ) ^ 2) :=
                mul_le_mul (abs_moebius_le_one d) (hriem hX_pos (by omega) hdX)
                  (divWeightSum_nonneg Υ X d) zero_le_one
            _ = 4 * X ^ 2 / (d : ℝ) ^ 2 := one_mul _
      _ = 4 * X ^ 2 * ∑ d ∈ Finset.Icc (D + 1) K, (1 : ℝ) / (d : ℝ) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by ring
      _ ≤ 4 * X ^ 2 * (1 / (((D + 1 : ℕ) : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le (D + 1) K (by omega)) (by positivity)
      _ = (4 / (D : ℝ)) * X ^ 2 := by push_cast; ring
      _ ≤ 0.0001 * X ^ 2 := by
          have : (4 : ℝ) / (D : ℝ) ≤ 0.0001 := by dsimp only [D]; norm_num
          exact mul_le_mul_of_nonneg_right this (sq_nonneg X)
  -- Far tail K + 1 ≤ d ≤ ⌊2 X⌋₊
  have hfar_err : |∑ d ∈ Finset.Icc (K + 1) ⌊2 * X⌋₊,
      (ArithmeticFunction.moebius d : ℝ) * divWeightSum Υ X d| ≤ 0.0005 * X ^ 2 := by
    have hK_pos : (0 : ℝ) < (K : ℝ) := by
      have h1D : 1 ≤ D := by dsimp only [D]; norm_num
      have : 1 ≤ K := le_trans h1D hD_le_K
      exact_mod_cast (by omega : 0 < K)
    calc |∑ d ∈ Finset.Icc (K + 1) ⌊2 * X⌋₊, (ArithmeticFunction.moebius d : ℝ) * divWeightSum Υ X d|
        ≤ ∑ d ∈ Finset.Icc (K + 1) ⌊2 * X⌋₊,
            |(ArithmeticFunction.moebius d : ℝ) * divWeightSum Υ X d| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ Finset.Icc (K + 1) ⌊2 * X⌋₊, 49 * M ^ 2 * X ^ 2 / (d : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun d hd => ?_
          rw [Finset.mem_Icc] at hd
          rw [abs_mul, abs_of_nonneg (divWeightSum_nonneg Υ X d)]
          calc |(ArithmeticFunction.moebius d : ℝ)| * divWeightSum Υ X d
              ≤ 1 * (49 * M ^ 2 * X ^ 2 / (d : ℝ) ^ 2) :=
                mul_le_mul (abs_moebius_le_one d) (htriv hX_pos (by omega))
                  (divWeightSum_nonneg Υ X d) zero_le_one
            _ = 49 * M ^ 2 * X ^ 2 / (d : ℝ) ^ 2 := one_mul _
      _ = 49 * M ^ 2 * X ^ 2 * ∑ d ∈ Finset.Icc (K + 1) ⌊2 * X⌋₊, (1 : ℝ) / (d : ℝ) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by ring
      _ ≤ 49 * M ^ 2 * X ^ 2 * (1 / (((K + 1 : ℕ) : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le (K + 1) ⌊2 * X⌋₊ (by omega)) (by positivity)
      _ = (49 * M ^ 2 / (K : ℝ)) * X ^ 2 := by push_cast; ring
      _ ≤ (98 * M ^ 2 / Real.sqrt X) * X ^ 2 := by
          have h1 : 49 * M ^ 2 / (K : ℝ) ≤ 98 * M ^ 2 / Real.sqrt X := by
            rw [div_le_div_iff₀ hK_pos (Real.sqrt_pos.mpr hX_pos)]
            nlinarith only [hK_ge_half, sq_nonneg M]
          exact mul_le_mul_of_nonneg_right h1 (sq_nonneg X)
      _ ≤ 0.0005 * X ^ 2 := by
          have h1 : 98 * M ^ 2 / Real.sqrt X ≤ 0.0005 := by
            rw [div_le_iff₀ (Real.sqrt_pos.mpr hX_pos)]
            nlinarith only [hsqrtX_M, sq_nonneg M]
          exact mul_le_mul_of_nonneg_right h1 (sq_nonneg X)
  linarith only [hmain_lo, (abs_le.mp hmid_err).1, (abs_le.mp hfar_err).1, sq_nonneg X]

section Sec6bMainHelpers

private theorem majorTermXY_coprime_lower (v₀ : Fin 4 → ℤ) (hv₀ : IsPrimitiveRootQuadruple v₀)
    (j : Fin 4) (P : Sec3.CircleParams) (hP : Sec3.Chosen P)
    (hgap : Sec3.delta - P.Θ₁ < P.C / (1 + P.C)) :
    let w := Sec3.swapCoord j v₀
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ x y : ℤ,
        2 * (x : ℝ) ∈ Set.Icc (Sec3.paramX N) (2 * Sec3.paramX N) →
        (y : ℝ) ∈ Set.Icc (Sec3.paramX N) (2 * Sec3.paramX N) →
        Int.gcd (2 * x) y = 1 →
        ∀ n : ℤ, Sec3.band N n → n ∈ Sec3.e4Admissible w →
          (1 / 2 : ℝ) * singularSeries w n ≤ partialSingularSeries w (wVec x y) (P.Q₀ N) n ∧
          c * Sec3.paramT N ^ Sec3.delta / (N : ℝ) ≤ archimedeanFactor w P N x y n ∧
          (c / 4) * singularSeries w n * (Sec3.paramT N ^ Sec3.delta / (N : ℝ)) ≤
            (majorTermXY w P N x y n).re := by
  intro w
  let gap : ℝ := Sec3.delta - P.Θ₁
  have hgap_pos : 0 < gap := sub_pos.mpr P.Θ₁_lt_delta
  let ε : ℝ := gap / 8000
  have hε_pos : 0 < ε := by positivity
  obtain ⟨B₆, hB₆, N₆, hN₆, h66⟩ := eq_6_6 v₀ hv₀ j P hP hgap
  obtain ⟨c_W, B_W, hc_W, hB_W, N_W, hN_W, hW⟩ := archimedeanFactor_lower v₀ hv₀ j P hP hgap
  obtain ⟨c_s, C_s, hc_s, _, h68⟩ := eq_6_8 v₀ hv₀ j ε hε_pos
  let D_ε : ℝ := PaperLib.Nat.divisorRpowBoundConst ε
  have hD_pos : 0 < D_ε := PaperLib.Nat.divisorRpowBoundConst_pos hε_pos
  let M₁ : ℕ := ⌈(20000 * D_ε / c_s) ^ (4000 / gap)⌉₊
  let M₂ : ℕ := ⌈(2 * B_W / c_W) ^ (1000 / (9 * gap))⌉₊
  let M₃ : ℕ := ⌈(8 * B₆ / (c_s * c_W)) ^ (8000 / (47 * gap))⌉₊
  let N₀ : ℕ := max (max N₆ N_W) (max M₁ (max M₂ M₃))
  have hN₀_ge1 : 1 ≤ N₀ := le_trans hN₆ (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨c_W / 2, by positivity, N₀, hN₀_ge1, fun N hN x y hx hy hcop n hband hadm => ?_⟩
  have hN_ge1 : 1 ≤ N := le_trans hN₀_ge1 hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hT_pos : 0 < Sec3.paramT (N : ℝ) := Real.rpow_pos_of_pos hN_pos _
  have hQ0_pos : 0 < P.Q₀ (N : ℝ) := Real.rpow_pos_of_pos hT_pos _
  have hFw : descartesForm w = 0 := swapCoord_descartesForm_zero hv₀.1 j
  have hprimw : IsPrimitiveQuadruple w := swapCoord_isPrimitive hv₀.2.1 j
  have hn_pos_R : (0 : ℝ) < (n : ℝ) := lt_of_le_of_lt (by positivity) hband.1
  have hn_pos : (0 : ℤ) < n := by exact_mod_cast hn_pos_R
  have hn_ne : n ≠ 0 := hn_pos.ne'
  have hnatAbs_le : (n.natAbs : ℝ) ≤ (N : ℝ) := by
    have heq : (n.natAbs : ℝ) = (n : ℝ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hn_pos.le]
    rw [heq]; exact_mod_cast hband.2.le
  have hS_lo : c_s * (N : ℝ) ^ (-ε) ≤ singularSeries w n := (h68 N n hband hadm).1
  have hS_pos : 0 < singularSeries w n := lt_of_lt_of_le (by positivity) hS_lo
  have hQ0_eq : P.Q₀ (N : ℝ) = (N : ℝ) ^ (gap / 2000) := by
    unfold Sec3.CircleParams.Q₀ Sec3.paramT
    rw [← Real.rpow_mul hN_pos.le]
    congr 1; dsimp only [gap]; ring
  have hK0_eq : P.K₀ (N : ℝ) = Sec3.paramT (N : ℝ) ^ (gap / 10) := by
    unfold Sec3.CircleParams.K₀ Sec3.CircleParams.Q₀
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le]
    congr 1; dsimp only [gap]; norm_num; ring
  -- 1. Partial singular series lower bound
  have hpart_lo : (1 / 2 : ℝ) * singularSeries w n ≤ partialSingularSeries w (wVec x y) (P.Q₀ N) n := by
    rw [partialSingularSeries_wVec_eq_eVec_of_coprime w x y n hcop]
    have hM1_le : M₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
    have hN_M1 : (20000 * D_ε / c_s) ^ (4000 / gap) ≤ (N : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast hM1_le)
    have hpow1 : 20000 * D_ε / c_s ≤ (N : ℝ) ^ (gap / 4000) := by
      calc 20000 * D_ε / c_s = ((20000 * D_ε / c_s) ^ (4000 / gap)) ^ (gap / 4000) := by
            rw [← Real.rpow_mul (by positivity),
              show (4000 / gap) * (gap / 4000) = 1 by field_simp [hgap_pos.ne'], Real.rpow_one]
        _ ≤ (N : ℝ) ^ (gap / 4000) := Real.rpow_le_rpow (by positivity) hN_M1 (by positivity)
    have hdiv_le : (n.natAbs.divisors.card : ℝ) ≤ D_ε * (N : ℝ) ^ ε :=
      le_trans (PaperLib.Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow hε_pos n.natAbs)
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hnatAbs_le hε_pos.le) hD_pos.le)
    have herr := abs_singularSeries_sub_partial_le w hFw hprimw hn_ne hQ0_pos
    have hratio : 10000 * D_ε * (N : ℝ) ^ ε / P.Q₀ (N : ℝ) ≤ (1 / 2 : ℝ) * (c_s * (N : ℝ) ^ (-ε)) := by
      rw [hQ0_eq]
      have hexp : (N : ℝ) ^ ε / (N : ℝ) ^ (gap / 2000) = (N : ℝ) ^ (-ε) / (N : ℝ) ^ (gap / 4000) := by
        rw [← Real.rpow_sub hN_pos, ← Real.rpow_sub hN_pos]
        congr 1; dsimp only [ε]; ring
      rw [mul_div_assoc, hexp]
      have h1 : 10000 * D_ε / (N : ℝ) ^ (gap / 4000) ≤ c_s / 2 := by
        rw [div_le_iff₀ (Real.rpow_pos_of_pos hN_pos _)]
        have := (div_le_iff₀ hc_s).mp hpow1
        linarith
      calc 10000 * D_ε * ((N : ℝ) ^ (-ε) / (N : ℝ) ^ (gap / 4000))
          = (10000 * D_ε / (N : ℝ) ^ (gap / 4000)) * (N : ℝ) ^ (-ε) := by ring
        _ ≤ (c_s / 2) * (N : ℝ) ^ (-ε) := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hN_pos.le _)
        _ = (1 / 2 : ℝ) * (c_s * (N : ℝ) ^ (-ε)) := by ring
    have hbound : |singularSeries w n - partialSingularSeries w (eVec 3) (P.Q₀ (N : ℝ)) n| ≤
        (1 / 2 : ℝ) * singularSeries w n := by
      calc |singularSeries w n - partialSingularSeries w (eVec 3) (P.Q₀ (N : ℝ)) n|
          ≤ 10000 * (n.natAbs.divisors.card : ℝ) / P.Q₀ (N : ℝ) := herr
        _ ≤ 10000 * (D_ε * (N : ℝ) ^ ε) / P.Q₀ (N : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv_le (by norm_num)) hQ0_pos.le
        _ = 10000 * D_ε * (N : ℝ) ^ ε / P.Q₀ (N : ℝ) := by ring
        _ ≤ (1 / 2 : ℝ) * (c_s * (N : ℝ) ^ (-ε)) := hratio
        _ ≤ (1 / 2 : ℝ) * singularSeries w n := mul_le_mul_of_nonneg_left hS_lo (by norm_num)
    linarith [(abs_le.mp hbound).2]
  -- 2. Archimedean factor lower bound
  have harch_lo : (c_W / 2) * Sec3.paramT (N : ℝ) ^ Sec3.delta / (N : ℝ) ≤
      archimedeanFactor w P (N : ℝ) x y n := by
    have hNW_le : N_W ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
    have hM2_le : M₂ ≤ N := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hN
    have hN_M2 : (2 * B_W / c_W) ^ (1000 / (9 * gap)) ≤ (N : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast hM2_le)
    have hpow2 : 2 * B_W / c_W ≤ (N : ℝ) ^ (9 * gap / 1000) := by
      calc 2 * B_W / c_W = ((2 * B_W / c_W) ^ (1000 / (9 * gap))) ^ (9 * gap / 1000) := by
            rw [← Real.rpow_mul (by positivity),
              show (1000 / (9 * gap)) * (9 * gap / 1000) = 1 by field_simp [hgap_pos.ne'],
              Real.rpow_one]
        _ ≤ (N : ℝ) ^ (9 * gap / 1000) := Real.rpow_le_rpow (by positivity) hN_M2 (by positivity)
    have hTK_eq : Sec3.paramT (N : ℝ) ^ P.Θ₁ * P.K₀ (N : ℝ) =
        Sec3.paramT (N : ℝ) ^ Sec3.delta / (N : ℝ) ^ (9 * gap / 1000) := by
      rw [hK0_eq, ← Real.rpow_add hT_pos,
        show (N : ℝ) ^ (9 * gap / 1000) = Sec3.paramT (N : ℝ) ^ (9 * gap / 10) by
          unfold Sec3.paramT; rw [← Real.rpow_mul hN_pos.le]; congr 1; ring,
        ← Real.rpow_sub hT_pos]
      congr 1; dsimp only [gap]; ring
    have herr_le : B_W * Sec3.paramT (N : ℝ) ^ P.Θ₁ * P.K₀ (N : ℝ) / (N : ℝ) ≤
        (c_W / 2) * Sec3.paramT (N : ℝ) ^ Sec3.delta / (N : ℝ) := by
      rw [mul_assoc B_W, hTK_eq]
      have h1 : B_W / (N : ℝ) ^ (9 * gap / 1000) ≤ c_W / 2 := by
        rw [div_le_iff₀ (Real.rpow_pos_of_pos hN_pos _)]
        have := (div_le_iff₀ hc_W).mp hpow2
        linarith
      calc B_W * (Sec3.paramT (N : ℝ) ^ Sec3.delta / (N : ℝ) ^ (9 * gap / 1000)) / (N : ℝ)
          = (B_W / (N : ℝ) ^ (9 * gap / 1000)) * (Sec3.paramT (N : ℝ) ^ Sec3.delta / (N : ℝ)) := by ring
        _ ≤ (c_W / 2) * (Sec3.paramT (N : ℝ) ^ Sec3.delta / (N : ℝ)) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (c_W / 2) * Sec3.paramT (N : ℝ) ^ Sec3.delta / (N : ℝ) := by ring
    have hhalf : c_W * Sec3.paramT (N : ℝ) ^ Sec3.delta / (N : ℝ) =
        2 * ((c_W / 2) * Sec3.paramT (N : ℝ) ^ Sec3.delta / (N : ℝ)) := by ring
    linarith [hW N hNW_le x y hx hy n hband, hhalf]
  -- 3. Major term real part lower bound
  have hmaj_lo : ((c_W / 2) / 4) * singularSeries w n * (Sec3.paramT (N : ℝ) ^ Sec3.delta / (N : ℝ)) ≤
      (majorTermXY w P (N : ℝ) x y n).re := by
    have hN6_le : N₆ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
    have hM3_le : M₃ ≤ N := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hN
    have hN_M3 : (8 * B₆ / (c_s * c_W)) ^ (8000 / (47 * gap)) ≤ (N : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast hM3_le)
    have hpow3 : 8 * B₆ / (c_s * c_W) ≤ (N : ℝ) ^ (47 * gap / 8000) := by
      calc 8 * B₆ / (c_s * c_W) =
            ((8 * B₆ / (c_s * c_W)) ^ (8000 / (47 * gap))) ^ (47 * gap / 8000) := by
            rw [← Real.rpow_mul (by positivity),
              show (8000 / (47 * gap)) * (47 * gap / 8000) = 1 by field_simp [hgap_pos.ne'],
              Real.rpow_one]
        _ ≤ (N : ℝ) ^ (47 * gap / 8000) := Real.rpow_le_rpow (by positivity) hN_M3 (by positivity)
    have hKQ_eq : Sec3.paramT (N : ℝ) ^ P.Θ₁ * P.K₀ (N : ℝ) ^ 2 * P.Q₀ (N : ℝ) ^ 4 =
        Sec3.paramT (N : ℝ) ^ Sec3.delta * (N : ℝ) ^ (-ε) / (N : ℝ) ^ (47 * gap / 8000) := by
      have hQ4 : P.Q₀ (N : ℝ) ^ 4 = Sec3.paramT (N : ℝ) ^ (gap / 5) := by
        unfold Sec3.CircleParams.Q₀
        rw [← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le]
        congr 1; dsimp only [gap]; norm_num; ring
      have hK2 : P.K₀ (N : ℝ) ^ 2 = Sec3.paramT (N : ℝ) ^ (gap / 5) := by
        rw [hK0_eq, ← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le]
        congr 1; norm_num; ring
      have hNpow : (N : ℝ) ^ (-ε) / (N : ℝ) ^ (47 * gap / 8000) =
          Sec3.paramT (N : ℝ) ^ (-(3 * gap / 5)) := by
        rw [← Real.rpow_sub hN_pos]
        unfold Sec3.paramT
        rw [← Real.rpow_mul hN_pos.le]
        congr 1; dsimp only [ε]; ring
      rw [hK2, hQ4, mul_div_assoc, hNpow, ← Real.rpow_add hT_pos, ← Real.rpow_add hT_pos,
        ← Real.rpow_add hT_pos]
      congr 1; dsimp only [gap]; ring
    have herr_le : B₆ * (Sec3.paramT (N : ℝ) ^ P.Θ₁ / (N : ℝ)) * P.K₀ (N : ℝ) ^ 2 * P.Q₀ (N : ℝ) ^ 4 ≤
        (c_W / 8) * singularSeries w n * (Sec3.paramT (N : ℝ) ^ Sec3.delta / (N : ℝ)) := by
      have hrew : B₆ * (Sec3.paramT (N : ℝ) ^ P.Θ₁ / (N : ℝ)) * P.K₀ (N : ℝ) ^ 2 * P.Q₀ (N : ℝ) ^ 4 =
          B₆ * (Sec3.paramT (N : ℝ) ^ P.Θ₁ * P.K₀ (N : ℝ) ^ 2 * P.Q₀ (N : ℝ) ^ 4) / (N : ℝ) := by ring
      rw [hrew, hKQ_eq]
      have h1 : B₆ / (N : ℝ) ^ (47 * gap / 8000) ≤ c_s * c_W / 8 := by
        rw [div_le_iff₀ (Real.rpow_pos_of_pos hN_pos _)]
        have := (div_le_iff₀ (mul_pos hc_s hc_W)).mp hpow3
        linarith
      calc B₆ * (Sec3.paramT (N : ℝ) ^ Sec3.delta * (N : ℝ) ^ (-ε) / (N : ℝ) ^ (47 * gap / 8000)) / (N : ℝ)
          = (B₆ / (N : ℝ) ^ (47 * gap / 8000)) * (N : ℝ) ^ (-ε) *
              (Sec3.paramT (N : ℝ) ^ Sec3.delta / (N : ℝ)) := by ring
        _ ≤ (c_s * c_W / 8) * (N : ℝ) ^ (-ε) * (Sec3.paramT (N : ℝ) ^ Sec3.delta / (N : ℝ)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hN_pos.le _)) (by positivity)
        _ = (c_W / 8) * (c_s * (N : ℝ) ^ (-ε)) * (Sec3.paramT (N : ℝ) ^ Sec3.delta / (N : ℝ)) := by ring
        _ ≤ (c_W / 8) * singularSeries w n * (Sec3.paramT (N : ℝ) ^ Sec3.delta / (N : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS_lo (by positivity)) (by positivity)
    have hprod_lo : (c_W / 4) * singularSeries w n * (Sec3.paramT (N : ℝ) ^ Sec3.delta / (N : ℝ)) ≤
        partialSingularSeries w (wVec x y) (P.Q₀ (N : ℝ)) n * archimedeanFactor w P (N : ℝ) x y n := by
      calc (c_W / 4) * singularSeries w n * (Sec3.paramT (N : ℝ) ^ Sec3.delta / (N : ℝ))
          = ((1 / 2 : ℝ) * singularSeries w n) *
              ((c_W / 2) * Sec3.paramT (N : ℝ) ^ Sec3.delta / (N : ℝ)) := by ring
        _ ≤ partialSingularSeries w (wVec x y) (P.Q₀ (N : ℝ)) n * archimedeanFactor w P (N : ℝ) x y n :=
            mul_le_mul hpart_lo harch_lo (by positivity) (by linarith)
    have hre_diff :
        |((majorTermXY w P (N : ℝ) x y n).re) -
          partialSingularSeries w (wVec x y) (P.Q₀ (N : ℝ)) n *
            archimedeanFactor w P (N : ℝ) x y n| ≤
        B₆ * (Sec3.paramT (N : ℝ) ^ P.Θ₁ / (N : ℝ)) * P.K₀ (N : ℝ) ^ 2 * P.Q₀ (N : ℝ) ^ 4 := by
      have hre_eq : (majorTermXY w P (N : ℝ) x y n -
            ((partialSingularSeries w (wVec x y) (P.Q₀ (N : ℝ)) n *
              archimedeanFactor w P (N : ℝ) x y n : ℝ) : ℂ)).re =
          (majorTermXY w P (N : ℝ) x y n).re -
            partialSingularSeries w (wVec x y) (P.Q₀ (N : ℝ)) n *
              archimedeanFactor w P (N : ℝ) x y n := by simp
      rw [← hre_eq]
      exact le_trans (Complex.abs_re_le_norm _) (h66 N hN6_le x y hx hy n)
    linarith [(abs_le.mp hre_diff).1]
  exact ⟨hpart_lo, harch_lo, hmaj_lo⟩

end Sec6bMainHelpers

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
  intro w
  obtain ⟨c₁, hc₁, N₁, hN₁, hmaj⟩ := majorTermXY_coprime_lower v₀ hv₀ j P hP hgap
  refine ⟨c₁ / 20, by positivity, fun Υ => ?_⟩
  obtain ⟨N₂, hN₂, hweight⟩ := coprime_smoothWeight_sum_lower Υ
  refine ⟨max N₁ N₂, le_trans hN₁ (le_max_left _ _), fun N hN n hband hadm => ?_⟩
  have hN_ge1 : 1 ≤ N := le_trans (le_trans hN₁ (le_max_left _ _)) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hT_pos : 0 < Sec3.paramT (N : ℝ) := Real.rpow_pos_of_pos hN_pos _
  have hX_pos : 0 < Sec3.paramX (N : ℝ) := Real.rpow_pos_of_pos hN_pos _
  have hFw : descartesForm w = 0 := swapCoord_descartesForm_zero hv₀.1 j
  rw [MN_eq_finsum_majorTermXY w hFw Υ P hN_pos n]
  let B : ℤ := ⌈2 * Sec3.paramX (N : ℝ)⌉ + 1
  have hB : 2 * Sec3.paramX (N : ℝ) ≤ (B : ℝ) := by
    dsimp only [B]; push_cast; linarith [Int.le_ceil (2 * Sec3.paramX (N : ℝ))]
  let S : Finset (ℤ × ℤ) := Finset.Icc 1 B ×ˢ Finset.Icc 1 B
  have hsupp : ∀ xy : ℤ × ℤ,
      Υ (2 * (xy.1 : ℝ) / Sec3.paramX (N : ℝ)) * Υ ((xy.2 : ℝ) / Sec3.paramX (N : ℝ)) ≠ 0 →
      xy ∈ S ∧
        2 * (xy.1 : ℝ) ∈ Set.Icc (Sec3.paramX (N : ℝ)) (2 * Sec3.paramX (N : ℝ)) ∧
        (xy.2 : ℝ) ∈ Set.Icc (Sec3.paramX (N : ℝ)) (2 * Sec3.paramX (N : ℝ)) := by
    intro xy hmul
    have hx := sw_mem_Icc Υ (left_ne_zero_of_mul hmul)
    have hy := sw_mem_Icc Υ (right_ne_zero_of_mul hmul)
    have hx1 : Sec3.paramX (N : ℝ) ≤ 2 * (xy.1 : ℝ) := by
      have := (le_div_iff₀ hX_pos).mp hx.1; linarith
    have hx2 : 2 * (xy.1 : ℝ) ≤ 2 * Sec3.paramX (N : ℝ) := (div_le_iff₀ hX_pos).mp hx.2
    have hy1 : Sec3.paramX (N : ℝ) ≤ (xy.2 : ℝ) := by
      have := (le_div_iff₀ hX_pos).mp hy.1; linarith
    have hy2 : (xy.2 : ℝ) ≤ 2 * Sec3.paramX (N : ℝ) := (div_le_iff₀ hX_pos).mp hy.2
    have hxZ1 : 1 ≤ xy.1 := by
      have : (0 : ℤ) < xy.1 := by exact_mod_cast (by linarith : (0 : ℝ) < (xy.1 : ℝ))
      omega
    have hyZ1 : 1 ≤ xy.2 := by
      have : (0 : ℤ) < xy.2 := by exact_mod_cast (by linarith : (0 : ℝ) < (xy.2 : ℝ))
      omega
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hxZ1, by exact_mod_cast (by linarith : (xy.1 : ℝ) ≤ (B : ℝ))⟩,
            Finset.mem_Icc.mpr ⟨hyZ1, by exact_mod_cast (by linarith : (xy.2 : ℝ) ≤ (B : ℝ))⟩⟩,
            ⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
  have hfin_MN :
      (∑ᶠ xy : ℤ × ℤ, if Int.gcd (2 * xy.1) xy.2 = 1 then
        ((Υ (2 * (xy.1 : ℝ) / Sec3.paramX (N : ℝ)) * Υ ((xy.2 : ℝ) / Sec3.paramX (N : ℝ)) : ℝ) : ℂ) *
          majorTermXY w P (N : ℝ) xy.1 xy.2 n
      else 0) =
      ∑ xy ∈ S, if Int.gcd (2 * xy.1) xy.2 = 1 then
        ((Υ (2 * (xy.1 : ℝ) / Sec3.paramX (N : ℝ)) * Υ ((xy.2 : ℝ) / Sec3.paramX (N : ℝ)) : ℝ) : ℂ) *
          majorTermXY w P (N : ℝ) xy.1 xy.2 n
      else 0 := by
    apply finsum_eq_sum_of_support_subset
    intro xy hxy
    rw [Function.mem_support] at hxy
    exact Finset.mem_coe.mpr (hsupp xy fun h0 => hxy (by simp [h0])).1
  have hfin_W :
      (∑ᶠ xy : ℤ × ℤ, if Int.gcd (2 * xy.1) xy.2 = 1 then
        Υ (2 * (xy.1 : ℝ) / Sec3.paramX (N : ℝ)) * Υ ((xy.2 : ℝ) / Sec3.paramX (N : ℝ))
      else 0) =
      ∑ xy ∈ S, if Int.gcd (2 * xy.1) xy.2 = 1 then
        Υ (2 * (xy.1 : ℝ) / Sec3.paramX (N : ℝ)) * Υ ((xy.2 : ℝ) / Sec3.paramX (N : ℝ))
      else 0 := by
    apply finsum_eq_sum_of_support_subset
    intro xy hxy
    rw [Function.mem_support] at hxy
    exact Finset.mem_coe.mpr (hsupp xy fun h0 => hxy (by simp [h0])).1
  rw [hfin_MN, Complex.re_sum]
  have hterm : ∀ xy ∈ S,
      (if Int.gcd (2 * xy.1) xy.2 = 1 then
        Υ (2 * (xy.1 : ℝ) / Sec3.paramX (N : ℝ)) * Υ ((xy.2 : ℝ) / Sec3.paramX (N : ℝ))
      else 0) * ((c₁ / 4) * singularSeries w n * (Sec3.paramT (N : ℝ) ^ Sec3.delta / (N : ℝ))) ≤
      (if Int.gcd (2 * xy.1) xy.2 = 1 then
        ((Υ (2 * (xy.1 : ℝ) / Sec3.paramX (N : ℝ)) * Υ ((xy.2 : ℝ) / Sec3.paramX (N : ℝ)) : ℝ) : ℂ) *
          majorTermXY w P (N : ℝ) xy.1 xy.2 n
      else 0).re := by
    intro xy _
    split_ifs with hcop
    · rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      by_cases h0 : Υ (2 * (xy.1 : ℝ) / Sec3.paramX (N : ℝ)) * Υ ((xy.2 : ℝ) / Sec3.paramX (N : ℝ)) = 0
      · rw [h0, zero_mul, zero_mul]
      · obtain ⟨_, hx, hy⟩ := hsupp xy h0
        have hlo := (hmaj N (le_trans (le_max_left _ _) hN) xy.1 xy.2 hx hy hcop n hband hadm).2.2
        exact mul_le_mul_of_nonneg_left hlo (mul_nonneg (Υ.nonneg _) (Υ.nonneg _))
    · simp
  have hS_nonneg : 0 ≤ singularSeries w n :=
    (singularSeries_swapCoord_seriesOK v₀ hv₀ j).1 N n hband
  have hTX_eq : Sec3.paramX (N : ℝ) ^ 2 * (Sec3.paramT (N : ℝ) ^ Sec3.delta / (N : ℝ)) =
      Sec3.paramT (N : ℝ) ^ (Sec3.delta - 1) := by
    have hTX : Sec3.paramT (N : ℝ) * Sec3.paramX (N : ℝ) ^ 2 = (N : ℝ) :=
      Sec3.paramT_mul_paramX_sq hN_pos.le
    rw [Real.rpow_sub hT_pos, Real.rpow_one]
    field_simp [hN_pos.ne', hT_pos.ne']
    nlinarith only [hTX]
  calc (c₁ / 20) * singularSeries w n * Sec3.paramT (N : ℝ) ^ (Sec3.delta - 1)
      = ((1 : ℝ) / 5 * Sec3.paramX (N : ℝ) ^ 2) *
          ((c₁ / 4) * singularSeries w n * (Sec3.paramT (N : ℝ) ^ Sec3.delta / (N : ℝ))) := by
        rw [← hTX_eq]; ring
    _ ≤ (∑ xy ∈ S, if Int.gcd (2 * xy.1) xy.2 = 1 then
          Υ (2 * (xy.1 : ℝ) / Sec3.paramX (N : ℝ)) * Υ ((xy.2 : ℝ) / Sec3.paramX (N : ℝ))
        else 0) *
          ((c₁ / 4) * singularSeries w n * (Sec3.paramT (N : ℝ) ^ Sec3.delta / (N : ℝ))) := by
        rw [← hfin_W]
        exact mul_le_mul_of_nonneg_right (hweight N (le_trans (le_max_right _ _) hN)) (by positivity)
    _ = ∑ xy ∈ S, (if Int.gcd (2 * xy.1) xy.2 = 1 then
          Υ (2 * (xy.1 : ℝ) / Sec3.paramX (N : ℝ)) * Υ ((xy.2 : ℝ) / Sec3.paramX (N : ℝ))
        else 0) *
          ((c₁ / 4) * singularSeries w n * (Sec3.paramT (N : ℝ) ^ Sec3.delta / (N : ℝ))) :=
        Finset.sum_mul _ _ _
    _ ≤ ∑ xy ∈ S, (if Int.gcd (2 * xy.1) xy.2 = 1 then
          ((Υ (2 * (xy.1 : ℝ) / Sec3.paramX (N : ℝ)) * Υ ((xy.2 : ℝ) / Sec3.paramX (N : ℝ)) : ℝ) : ℂ) *
            majorTermXY w P (N : ℝ) xy.1 xy.2 n
        else 0).re := Finset.sum_le_sum hterm

section Sec6bDiffHelpers

private theorem abs_entry_le_frobNormInt (γ : Gamma) (i j : Fin 4) :
    |(γ.val.val i j : ℝ)| ≤ frobNormInt γ.val.val := by
  unfold frobNormInt frobNorm frobNormSq
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  have h1 : ((γ.val.val.map (Int.cast : ℤ → ℝ)) i j) ^ 2 ≤
      ∑ j' : Fin 4, ((γ.val.val.map (Int.cast : ℤ → ℝ)) i j') ^ 2 :=
    Finset.single_le_sum (f := fun j' => ((γ.val.val.map (Int.cast : ℤ → ℝ)) i j') ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have h2 : ∑ j' : Fin 4, ((γ.val.val.map (Int.cast : ℤ → ℝ)) i j') ^ 2 ≤
      ∑ i' : Fin 4, ∑ j' : Fin 4, ((γ.val.val.map (Int.cast : ℤ → ℝ)) i' j') ^ 2 :=
    Finset.single_le_sum
      (f := fun i' => ∑ j' : Fin 4, ((γ.val.val.map (Int.cast : ℤ → ℝ)) i' j') ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  simpa only [Matrix.map_apply] using h1.trans h2

private theorem shift_le_of_mem_familyPairs (w : Fin 4 → ℤ) (P : Sec3.CircleParams) {N : ℝ}
    (hN : 1 ≤ N) {p : Gamma × Gamma} (hp : p ∈ Sec3.familyPairs w P N) :
    ((Sec5b.tag w p).shift : ℝ) ≤ 16 * (∑ k : Fin 4, |(w k : ℝ)|) * Sec3.paramT N := by
  rw [Sec3.mem_familyPairs] at hp
  have hT_pos : 0 < Sec3.paramT N := Real.rpow_pos_of_pos (by linarith) _
  have hT1_pos : 0 < P.T₁ N := Real.rpow_pos_of_pos hT_pos _
  have hT2_pos : 0 < P.T₂ N := Real.rpow_pos_of_pos hT1_pos _
  have hT12 : P.T₁ N * P.T₂ N = Sec3.paramT N := by
    unfold Sec3.CircleParams.T₂ Sec3.CircleParams.T₁
    rw [← Real.rpow_mul hT_pos.le, ← Real.rpow_add hT_pos]
    have h1C : (1 + P.C) ≠ 0 := by linarith [P.C_pos]
    have hexp : 1 / (1 + P.C) + 1 / (1 + P.C) * P.C = 1 := by field_simp [h1C]
    rw [hexp, Real.rpow_one]
  have hp1 : frobNormInt p.1.val.val < 2 * P.T₁ N := hp.2.1.2
  have hp2 : frobNormInt p.2.val.val < 2 * P.T₂ N := hp.2.2.1.2
  have hshift_eq : ((Sec5b.tag w p).shift : ℝ) =
      ∑ k : Fin 4, (∑ l : Fin 4, (p.1.val.val 0 l : ℝ) * (p.2.val.val l k : ℝ)) * (w k : ℝ) := by
    change (vGamma w (p.1 * p.2) 0 : ℝ) = _
    unfold vGamma
    have hmul : (p.1 * p.2).val.val = p.1.val.val * p.2.val.val := rfl
    rw [hmul]
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Int.cast_sum, Int.cast_mul]
  rw [hshift_eq]
  calc ∑ k : Fin 4, (∑ l : Fin 4, (p.1.val.val 0 l : ℝ) * (p.2.val.val l k : ℝ)) * (w k : ℝ)
      ≤ ∑ k : Fin 4, |(∑ l : Fin 4, (p.1.val.val 0 l : ℝ) * (p.2.val.val l k : ℝ)) * (w k : ℝ)| :=
        Finset.sum_le_sum fun _ _ => le_abs_self _
    _ ≤ ∑ k : Fin 4, (16 * (P.T₁ N * P.T₂ N)) * |(w k : ℝ)| := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        calc |∑ l : Fin 4, (p.1.val.val 0 l : ℝ) * (p.2.val.val l k : ℝ)|
            ≤ ∑ l : Fin 4, |(p.1.val.val 0 l : ℝ) * (p.2.val.val l k : ℝ)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _l : Fin 4, (2 * P.T₁ N) * (2 * P.T₂ N) := by
              refine Finset.sum_le_sum fun l _ => ?_
              rw [abs_mul]
              exact mul_le_mul
                (le_trans (abs_entry_le_frobNormInt p.1 0 l) hp1.le)
                (le_trans (abs_entry_le_frobNormInt p.2 l k) hp2.le)
                (abs_nonneg _) (by positivity)
          _ = 16 * (P.T₁ N * P.T₂ N) := by simp; ring
    _ = 16 * (∑ k : Fin 4, |(w k : ℝ)|) * Sec3.paramT N := by
        rw [← Finset.mul_sum, hT12]; ring

private theorem eval_nonneg_of_isValid {frakF : Sec5b.ShiftedQuadForm} (hv : frakF.IsValid)
    (u v : ℤ) : 0 ≤ frakF.form.eval u v := by
  obtain ⟨_, hA, _, hdet⟩ := hv
  have hident : frakF.form.A * frakF.form.eval u v =
      (frakF.form.A * u + frakF.form.B * v) ^ 2 + frakF.form.det * v ^ 2 := by
    unfold Sec5b.BinaryQuadForm.eval Sec5b.BinaryQuadForm.det
    ring
  rw [hdet] at hident
  have hnonneg : 0 ≤ frakF.form.A * frakF.form.eval u v := by
    nlinarith [sq_nonneg (frakF.form.A * u + frakF.form.B * v), sq_nonneg (frakF.shift * v)]
  nlinarith

private theorem norm_majorTermXY_le_sum_hatFnFT (w : Fin 4 → ℤ) (P : Sec3.CircleParams) {N : ℝ}
    (hN : 1 ≤ N) (x y n : ℤ) :
    ‖majorTermXY w P N x y n‖ ≤
      4 * P.Q₀ N ^ 2 * (P.K₀ N / N) *
        ∑ p ∈ Sec3.familyPairs w P N,
          Sec3.hatFnFT ((((Sec5b.tag w p).eval (2 * x) y - n : ℤ) : ℝ) * (P.K₀ N / N)) := by
  have hN_pos : 0 < N := by linarith
  have hT_ge1 : 1 ≤ Sec3.paramT N := Real.one_le_rpow hN (by norm_num)
  have hQ0_ge1 : 1 ≤ P.Q₀ N :=
    Real.one_le_rpow hT_ge1 (div_nonneg (sub_nonneg.mpr P.Θ₁_lt_delta.le) (by norm_num))
  have hK0_pos : 0 < P.K₀ N := sq_pos_of_pos (lt_of_lt_of_le zero_lt_one hQ0_ge1)
  have ha_pos : 0 < N / P.K₀ N := div_pos hN_pos hK0_pos
  unfold majorTermXY
  have hint_norm : ∀ p : Gamma × Gamma,
      ‖∫ β : ℝ, (Sec3.hatFn (N / P.K₀ N * β) : ℂ) *
          eChar (β * (((Sec5b.tag w p).eval (2 * x) y - n : ℤ) : ℝ))‖ =
      (P.K₀ N / N) *
        Sec3.hatFnFT ((((Sec5b.tag w p).eval (2 * x) y - n : ℤ) : ℝ) * (P.K₀ N / N)) := by
    intro p
    rw [integral_hatFn_mul_eChar ha_pos, Complex.norm_real, Real.norm_eq_abs, inv_div,
      show (((Sec5b.tag w p).eval (2 * x) y - n : ℤ) : ℝ) / (N / P.K₀ N) =
        (((Sec5b.tag w p).eval (2 * x) y - n : ℤ) : ℝ) * (P.K₀ N / N) by
        field_simp [hN_pos.ne', hK0_pos.ne']]
    exact abs_of_nonneg (mul_nonneg (div_nonneg hK0_pos.le hN_pos.le) (hatFnFT_nonneg _))
  have hqr_count : (∑ q ∈ Finset.Ico 1 ⌈P.Q₀ N⌉₊,
      (((Finset.range q).filter fun r => Nat.Coprime r q).card : ℝ)) ≤ 4 * P.Q₀ N ^ 2 := by
    have hceil_le : (⌈P.Q₀ N⌉₊ : ℝ) ≤ 2 * P.Q₀ N := by
      have := Nat.ceil_lt_add_one (le_trans zero_le_one hQ0_ge1)
      linarith
    calc ∑ q ∈ Finset.Ico 1 ⌈P.Q₀ N⌉₊, (((Finset.range q).filter fun r => Nat.Coprime r q).card : ℝ)
        ≤ ∑ _q ∈ Finset.Ico 1 ⌈P.Q₀ N⌉₊, (⌈P.Q₀ N⌉₊ : ℝ) := by
          refine Finset.sum_le_sum fun q hq => ?_
          have hq_lt : q < ⌈P.Q₀ N⌉₊ := (Finset.mem_Ico.mp hq).2
          have h1 : ((Finset.range q).filter fun r => Nat.Coprime r q).card ≤ q := by
            have := Finset.card_filter_le (Finset.range q) (fun r => Nat.Coprime r q)
            simpa only [Finset.card_range] using this
          exact_mod_cast le_trans h1 hq_lt.le
      _ = ((Finset.Ico 1 ⌈P.Q₀ N⌉₊).card : ℝ) * (⌈P.Q₀ N⌉₊ : ℝ) := by simp
      _ ≤ (⌈P.Q₀ N⌉₊ : ℝ) * (⌈P.Q₀ N⌉₊ : ℝ) := by
          have hcard : (Finset.Ico 1 ⌈P.Q₀ N⌉₊).card ≤ ⌈P.Q₀ N⌉₊ := by rw [Nat.card_Ico]; omega
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg _)
      _ ≤ (2 * P.Q₀ N) * (2 * P.Q₀ N) :=
          mul_le_mul hceil_le hceil_le (Nat.cast_nonneg _) (by positivity)
      _ = 4 * P.Q₀ N ^ 2 := by ring
  calc ‖∑ q ∈ Finset.Ico 1 ⌈P.Q₀ N⌉₊, ∑ r ∈ Finset.range q with Nat.Coprime r q,
        ∑ p ∈ Sec3.familyPairs w P N,
          eqChar q ((r : ℤ) * (stdInner (wVec x y) (vGamma w (p.1 * p.2)) - n)) *
            ∫ β : ℝ, (Sec3.hatFn (N / P.K₀ N * β) : ℂ) *
              eChar (β * (((Sec5b.tag w p).eval (2 * x) y - n : ℤ) : ℝ))‖
      ≤ ∑ q ∈ Finset.Ico 1 ⌈P.Q₀ N⌉₊, ∑ r ∈ Finset.range q with Nat.Coprime r q,
        ∑ p ∈ Sec3.familyPairs w P N,
          (P.K₀ N / N) *
            Sec3.hatFnFT ((((Sec5b.tag w p).eval (2 * x) y - n : ℤ) : ℝ) * (P.K₀ N / N)) := by
        refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun q _ => ?_)
        refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun r _ => ?_)
        refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun p _ => ?_)
        rw [norm_mul, show ‖eqChar q ((r : ℤ) * (stdInner (wVec x y) (vGamma w (p.1 * p.2)) - n))‖ = 1 by
          unfold eqChar; exact norm_eChar _, one_mul, hint_norm p]
    _ = (∑ q ∈ Finset.Ico 1 ⌈P.Q₀ N⌉₊,
          (((Finset.range q).filter fun r => Nat.Coprime r q).card : ℝ)) *
        ((P.K₀ N / N) * ∑ p ∈ Sec3.familyPairs w P N,
          Sec3.hatFnFT ((((Sec5b.tag w p).eval (2 * x) y - n : ℤ) : ℝ) * (P.K₀ N / N))) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    _ ≤ (4 * P.Q₀ N ^ 2) *
        ((P.K₀ N / N) * ∑ p ∈ Sec3.familyPairs w P N,
          Sec3.hatFnFT ((((Sec5b.tag w p).eval (2 * x) y - n : ℤ) : ℝ) * (P.K₀ N / N))) :=
        mul_le_mul_of_nonneg_right hqr_count
          (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => hatFnFT_nonneg _))
    _ = 4 * P.Q₀ N ^ 2 * (P.K₀ N / N) * ∑ p ∈ Sec3.familyPairs w P N,
          Sec3.hatFnFT ((((Sec5b.tag w p).eval (2 * x) y - n : ℤ) : ℝ) * (P.K₀ N / N)) := by ring

private theorem sum_norm_majorTermXY_le (v₀ : Fin 4 → ℤ) (hv₀ : IsPrimitiveRootQuadruple v₀)
    (j : Fin 4) (P : Sec3.CircleParams) (hP : Sec3.Chosen P)
    (hgap : Sec3.delta - P.Θ₁ < P.C / (1 + P.C)) (ε : ℝ) (hε : 0 < ε) :
    let w := Sec3.swapCoord j v₀
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ x y : ℤ,
        2 * (x : ℝ) ∈ Set.Icc (Sec3.paramX N) (2 * Sec3.paramX N) →
        (y : ℝ) ∈ Set.Icc (Sec3.paramX N) (2 * Sec3.paramX N) →
        ∀ S : Finset ℤ, (∀ n ∈ S, n < (N : ℤ)) →
          ∑ n ∈ S, ‖majorTermXY w P N x y n‖ ≤ C * (N : ℝ) ^ ε * Sec3.paramT N ^ Sec3.delta := by
  intro w
  obtain ⟨B₆, hB₆, N₆, hN₆, h66⟩ := eq_6_6 v₀ hv₀ j P hP hgap
  obtain ⟨C_F, hC_F, hcard⟩ := Sec3.card_familyPairs_le w P
  let D_ε : ℝ := PaperLib.Nat.divisorRpowBoundConst ε
  have hD_pos : 0 < D_ε := PaperLib.Nat.divisorRpowBoundConst_pos hε
  let W_w : ℝ := 32 * (∑ k : Fin 4, |(w k : ℝ)| + 1)
  have hWw_pos : 0 < W_w := by
    have : 0 ≤ ∑ k : Fin 4, |(w k : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    dsimp only [W_w]; linarith
  let M_sh : ℕ := ⌈W_w ^ ((100 : ℝ) / 99)⌉₊
  let N₀ : ℕ := max N₆ (max 1 M_sh)
  have hN₀_ge1 : 1 ≤ N₀ := le_trans (le_max_left 1 M_sh) (le_max_right _ _)
  refine ⟨6 * C_F + 70000 * D_ε * C_F + 3 * B₆, by positivity, N₀, hN₀_ge1,
    fun N hN x y hx hy S hS => ?_⟩
  have hN_ge1 : 1 ≤ N := le_trans hN₀_ge1 hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ge_one : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge1
  have hT_ge1 : 1 ≤ Sec3.paramT (N : ℝ) := Real.one_le_rpow hN_ge_one (by norm_num)
  have hT_pos : 0 < Sec3.paramT (N : ℝ) := lt_of_lt_of_le zero_lt_one hT_ge1
  have hQ0_ge1 : 1 ≤ P.Q₀ (N : ℝ) :=
    Real.one_le_rpow hT_ge1 (div_nonneg (sub_nonneg.mpr P.Θ₁_lt_delta.le) (by norm_num))
  have hK0_ge1 : 1 ≤ P.K₀ (N : ℝ) := by
    unfold Sec3.CircleParams.K₀; nlinarith
  have hK0_pos : 0 < P.K₀ (N : ℝ) := lt_of_lt_of_le zero_lt_one hK0_ge1
  have hNε_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ ε := Real.one_le_rpow hN_ge_one hε.le
  have hFw : descartesForm w = 0 := swapCoord_descartesForm_zero hv₀.1 j
  have hprimw : IsPrimitiveQuadruple w := swapCoord_isPrimitive hv₀.2.1 j
  let F := Sec3.familyPairs w P (N : ℝ)
  have hF_le : (F.card : ℝ) ≤ C_F * Sec3.paramT (N : ℝ) ^ Sec3.delta := hcard N hN_ge1
  have hgap_lt1 : Sec3.delta - P.Θ₁ < 1 := by linarith [Sec3.delta_lt_two, P.one_lt_Θ₁]
  have hQ4_le_N : P.Q₀ (N : ℝ) ^ 2 * P.K₀ (N : ℝ) ≤ (N : ℝ) := by
    have h1 : P.Q₀ (N : ℝ) ^ 2 * P.K₀ (N : ℝ) = (N : ℝ) ^ ((Sec3.delta - P.Θ₁) / 500) := by
      unfold Sec3.CircleParams.K₀ Sec3.CircleParams.Q₀ Sec3.paramT
      rw [← pow_add, ← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le, ← Real.rpow_mul hN_pos.le]
      congr 1; norm_num; ring
    rw [h1]
    calc (N : ℝ) ^ ((Sec3.delta - P.Θ₁) / 500)
        ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN_ge_one (by linarith)
      _ = (N : ℝ) := Real.rpow_one _
  have hK0_le_N : P.K₀ (N : ℝ) ≤ (N : ℝ) := by
    have h1 : 1 ≤ P.Q₀ (N : ℝ) ^ 2 := by nlinarith
    nlinarith
  let S₀ : Finset ℤ := S.filter (fun n => n = 0)
  let S_mid : Finset ℤ := S.filter (fun n => -(N : ℤ) ≤ n ∧ n ≠ 0)
  let S_neg : Finset ℤ := S.filter (fun n => n < -(N : ℤ))
  have hS_sub : S ⊆ S₀ ∪ (S_mid ∪ S_neg) := by
    intro n hn
    simp only [S₀, S_mid, S_neg, Finset.mem_union, Finset.mem_filter]
    by_cases h0 : n = 0
    · left; exact ⟨hn, h0⟩
    · right
      by_cases hge : -(N : ℤ) ≤ n
      · left; exact ⟨hn, hge, h0⟩
      · right; exact ⟨hn, by omega⟩
  -- Part 1: n = 0
  have hpart0 : ∑ n ∈ S₀, ‖majorTermXY w P (N : ℝ) x y n‖ ≤
      4 * C_F * (N : ℝ) ^ ε * Sec3.paramT (N : ℝ) ^ Sec3.delta := by
    have hcard0 : (S₀.card : ℝ) ≤ 1 := by
      have hsub0 : S₀ ⊆ {0} := fun n hn => by
        rw [Finset.mem_singleton]; exact (Finset.mem_filter.mp hn).2
      exact_mod_cast le_trans (Finset.card_le_card hsub0) (by simp)
    calc ∑ n ∈ S₀, ‖majorTermXY w P (N : ℝ) x y n‖
        ≤ ∑ _n ∈ S₀, 4 * C_F * Sec3.paramT (N : ℝ) ^ Sec3.delta := by
          refine Finset.sum_le_sum fun n _ => ?_
          have h1 := norm_majorTermXY_le_sum_hatFnFT w P hN_ge_one x y n
          have hsum1 : ∑ p ∈ F,
              Sec3.hatFnFT ((((Sec5b.tag w p).eval (2 * x) y - n : ℤ) : ℝ) * (P.K₀ (N : ℝ) / (N : ℝ))) ≤
              (F.card : ℝ) := by
            calc _ ≤ ∑ _p ∈ F, (1 : ℝ) := Finset.sum_le_sum fun p _ => hatFnFT_le_one _
              _ = (F.card : ℝ) := by simp
          have hrat : P.Q₀ (N : ℝ) ^ 2 * (P.K₀ (N : ℝ) / (N : ℝ)) ≤ 1 := by
            rw [← mul_div_assoc, div_le_one hN_pos]; exact hQ4_le_N
          calc ‖majorTermXY w P (N : ℝ) x y n‖
              ≤ 4 * P.Q₀ (N : ℝ) ^ 2 * (P.K₀ (N : ℝ) / (N : ℝ)) * (F.card : ℝ) :=
                le_trans h1 (mul_le_mul_of_nonneg_left hsum1 (by positivity))
            _ = 4 * (P.Q₀ (N : ℝ) ^ 2 * (P.K₀ (N : ℝ) / (N : ℝ))) * (F.card : ℝ) := by ring
            _ ≤ 4 * 1 * (C_F * Sec3.paramT (N : ℝ) ^ Sec3.delta) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hrat (by norm_num)) hF_le
                  (Nat.cast_nonneg _) (by norm_num)
            _ = 4 * C_F * Sec3.paramT (N : ℝ) ^ Sec3.delta := by ring
      _ = (S₀.card : ℝ) * (4 * C_F * Sec3.paramT (N : ℝ) ^ Sec3.delta) := by simp
      _ ≤ 1 * (4 * C_F * Sec3.paramT (N : ℝ) ^ Sec3.delta) :=
          mul_le_mul_of_nonneg_right hcard0 (by positivity)
      _ ≤ (N : ℝ) ^ ε * (4 * C_F * Sec3.paramT (N : ℝ) ^ Sec3.delta) :=
          mul_le_mul_of_nonneg_right hNε_ge1 (by positivity)
      _ = 4 * C_F * (N : ℝ) ^ ε * Sec3.paramT (N : ℝ) ^ Sec3.delta := by ring
  -- Part 2: -(N : ℤ) ≤ n < N, n ≠ 0
  have hpart_mid : ∑ n ∈ S_mid, ‖majorTermXY w P (N : ℝ) x y n‖ ≤
      (70000 * D_ε * C_F + 3 * B₆) * (N : ℝ) ^ ε * Sec3.paramT (N : ℝ) ^ Sec3.delta := by
    have hN6_le : N₆ ≤ N := le_trans (le_max_left _ _) hN
    have hpt : ∀ n ∈ S_mid, ‖majorTermXY w P (N : ℝ) x y n‖ ≤
        (10000 * D_ε * (N : ℝ) ^ ε) * archimedeanFactor w P (N : ℝ) x y n +
          B₆ * (Sec3.paramT (N : ℝ) ^ P.Θ₁ / (N : ℝ)) * P.K₀ (N : ℝ) ^ 2 * P.Q₀ (N : ℝ) ^ 4 := by
      intro n hn
      have ⟨hnS, hge, hne⟩ := Finset.mem_filter.mp hn
      have hlt : n < (N : ℤ) := hS n hnS
      have hnat_le : (n.natAbs : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : n.natAbs ≤ N)
      have hpart_le : |partialSingularSeries w (wVec x y) (P.Q₀ (N : ℝ)) n| ≤
          10000 * D_ε * (N : ℝ) ^ ε := by
        calc |partialSingularSeries w (wVec x y) (P.Q₀ (N : ℝ)) n|
            ≤ 10000 * (n.natAbs.divisors.card : ℝ) :=
              abs_partialSingularSeries_le w hFw hprimw x y hne (P.Q₀ (N : ℝ))
          _ ≤ 10000 * (D_ε * (n.natAbs : ℝ) ^ ε) :=
              mul_le_mul_of_nonneg_left
                (PaperLib.Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow hε n.natAbs) (by norm_num)
          _ ≤ 10000 * (D_ε * (N : ℝ) ^ ε) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hnat_le hε.le)
                  hD_pos.le) (by norm_num)
          _ = 10000 * D_ε * (N : ℝ) ^ ε := by ring
      have harch0 : 0 ≤ archimedeanFactor w P (N : ℝ) x y n := by
        unfold archimedeanFactor
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => hatFnFT_nonneg _)
      have hdiff := h66 N hN6_le x y hx hy n
      have htri : ‖majorTermXY w P (N : ℝ) x y n‖ ≤
          ‖((partialSingularSeries w (wVec x y) (P.Q₀ (N : ℝ)) n *
            archimedeanFactor w P (N : ℝ) x y n : ℝ) : ℂ)‖ +
          ‖majorTermXY w P (N : ℝ) x y n -
            ((partialSingularSeries w (wVec x y) (P.Q₀ (N : ℝ)) n *
              archimedeanFactor w P (N : ℝ) x y n : ℝ) : ℂ)‖ := by
        have := norm_add_le
          ((partialSingularSeries w (wVec x y) (P.Q₀ (N : ℝ)) n *
            archimedeanFactor w P (N : ℝ) x y n : ℝ) : ℂ)
          (majorTermXY w P (N : ℝ) x y n -
            ((partialSingularSeries w (wVec x y) (P.Q₀ (N : ℝ)) n *
              archimedeanFactor w P (N : ℝ) x y n : ℝ) : ℂ))
        simpa only [add_sub_cancel] using this
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg harch0] at htri
      exact le_trans htri (add_le_add (mul_le_mul_of_nonneg_right hpart_le harch0) hdiff)
    have harch_sum : ∑ n ∈ S_mid, archimedeanFactor w P (N : ℝ) x y n ≤
        7 * C_F * Sec3.paramT (N : ℝ) ^ Sec3.delta := by
      let H : ℝ := (N : ℝ) / P.K₀ (N : ℝ)
      have hH_ge1 : 1 ≤ H := (one_le_div hK0_pos).mpr hK0_le_N
      have hrew : ∀ n ∈ S_mid, archimedeanFactor w P (N : ℝ) x y n =
          ∑ p ∈ F, (1 / H) * Sec3.hatFnFT ((((Sec5b.tag w p).eval (2 * x) y - n : ℤ) : ℝ) / H) := by
        intro n _
        unfold archimedeanFactor
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        have h1 : P.K₀ (N : ℝ) / (N : ℝ) = 1 / H := by
          dsimp only [H]; field_simp [hN_pos.ne', hK0_pos.ne']
        rw [h1, mul_one_div]
      calc ∑ n ∈ S_mid, archimedeanFactor w P (N : ℝ) x y n
          = ∑ n ∈ S_mid, ∑ p ∈ F,
              (1 / H) * Sec3.hatFnFT ((((Sec5b.tag w p).eval (2 * x) y - n : ℤ) : ℝ) / H) :=
            Finset.sum_congr rfl hrew
        _ = ∑ p ∈ F, ∑ n ∈ S_mid,
              (1 / H) * Sec3.hatFnFT ((((Sec5b.tag w p).eval (2 * x) y - n : ℤ) : ℝ) / H) :=
            Finset.sum_comm
        _ ≤ ∑ _p ∈ F, (7 : ℝ) := Finset.sum_le_sum fun p _ => sum_hatFnFT_le hH_ge1 _ S_mid
        _ = 7 * (F.card : ℝ) := by simp [mul_comm]
        _ ≤ 7 * (C_F * Sec3.paramT (N : ℝ) ^ Sec3.delta) := mul_le_mul_of_nonneg_left hF_le (by norm_num)
        _ = 7 * C_F * Sec3.paramT (N : ℝ) ^ Sec3.delta := by ring
    have hcard_mid : (S_mid.card : ℝ) ≤ 3 * (N : ℝ) := by
      have hsub_mid : S_mid ⊆ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
        intro n hn
        have ⟨hnS, hge, _⟩ := Finset.mem_filter.mp hn
        exact Finset.mem_Icc.mpr ⟨hge, (hS n hnS).le⟩
      have h1 : (S_mid.card : ℝ) ≤ ((Finset.Icc (-(N : ℤ)) (N : ℤ)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub_mid
      rw [Int.card_Icc] at h1
      have htoNat : (((N : ℤ) + 1 - -(N : ℤ)).toNat : ℕ) = 2 * N + 1 := by omega
      rw [htoNat] at h1
      push_cast at h1
      linarith
    have hKQ_le : Sec3.paramT (N : ℝ) ^ P.Θ₁ * P.K₀ (N : ℝ) ^ 2 * P.Q₀ (N : ℝ) ^ 4 ≤
        Sec3.paramT (N : ℝ) ^ Sec3.delta := by
      have hrew : Sec3.paramT (N : ℝ) ^ P.Θ₁ * P.K₀ (N : ℝ) ^ 2 * P.Q₀ (N : ℝ) ^ 4 =
          Sec3.paramT (N : ℝ) ^ (P.Θ₁ + 2 * (Sec3.delta - P.Θ₁) / 5) := by
        unfold Sec3.CircleParams.K₀ Sec3.CircleParams.Q₀
        rw [← pow_mul, mul_assoc, ← pow_add, ← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le,
          ← Real.rpow_add hT_pos]
        congr 1; norm_num; ring
      rw [hrew]
      exact Real.rpow_le_rpow_of_exponent_le hT_ge1 (by linarith [P.Θ₁_lt_delta])
    calc ∑ n ∈ S_mid, ‖majorTermXY w P (N : ℝ) x y n‖
        ≤ ∑ n ∈ S_mid, ((10000 * D_ε * (N : ℝ) ^ ε) * archimedeanFactor w P (N : ℝ) x y n +
            B₆ * (Sec3.paramT (N : ℝ) ^ P.Θ₁ / (N : ℝ)) * P.K₀ (N : ℝ) ^ 2 * P.Q₀ (N : ℝ) ^ 4) :=
          Finset.sum_le_sum hpt
      _ = (10000 * D_ε * (N : ℝ) ^ ε) * (∑ n ∈ S_mid, archimedeanFactor w P (N : ℝ) x y n) +
            (S_mid.card : ℝ) *
              (B₆ * (Sec3.paramT (N : ℝ) ^ P.Θ₁ / (N : ℝ)) * P.K₀ (N : ℝ) ^ 2 * P.Q₀ (N : ℝ) ^ 4) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (10000 * D_ε * (N : ℝ) ^ ε) * (7 * C_F * Sec3.paramT (N : ℝ) ^ Sec3.delta) +
            (3 * (N : ℝ)) *
              (B₆ * (Sec3.paramT (N : ℝ) ^ P.Θ₁ / (N : ℝ)) * P.K₀ (N : ℝ) ^ 2 * P.Q₀ (N : ℝ) ^ 4) :=
          add_le_add (mul_le_mul_of_nonneg_left harch_sum (by positivity))
            (mul_le_mul_of_nonneg_right hcard_mid (by positivity))
      _ = 70000 * D_ε * C_F * (N : ℝ) ^ ε * Sec3.paramT (N : ℝ) ^ Sec3.delta +
            3 * B₆ * (Sec3.paramT (N : ℝ) ^ P.Θ₁ * P.K₀ (N : ℝ) ^ 2 * P.Q₀ (N : ℝ) ^ 4) := by
          field_simp [hN_pos.ne']; ring
      _ ≤ 70000 * D_ε * C_F * (N : ℝ) ^ ε * Sec3.paramT (N : ℝ) ^ Sec3.delta +
            3 * B₆ * ((N : ℝ) ^ ε * Sec3.paramT (N : ℝ) ^ Sec3.delta) := by
          have h1 : Sec3.paramT (N : ℝ) ^ P.Θ₁ * P.K₀ (N : ℝ) ^ 2 * P.Q₀ (N : ℝ) ^ 4 ≤
              (N : ℝ) ^ ε * Sec3.paramT (N : ℝ) ^ Sec3.delta := by
            calc _ ≤ 1 * Sec3.paramT (N : ℝ) ^ Sec3.delta := by rw [one_mul]; exact hKQ_le
              _ ≤ (N : ℝ) ^ ε * Sec3.paramT (N : ℝ) ^ Sec3.delta :=
                  mul_le_mul_of_nonneg_right hNε_ge1 (Real.rpow_nonneg hT_pos.le _)
          have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 3 * B₆ by positivity)
          linarith only [h2]
      _ = (70000 * D_ε * C_F + 3 * B₆) * (N : ℝ) ^ ε * Sec3.paramT (N : ℝ) ^ Sec3.delta := by ring
  -- Part 3: n < -(N : ℤ)
  have hpart_neg : ∑ n ∈ S_neg, ‖majorTermXY w P (N : ℝ) x y n‖ ≤
      2 * C_F * (N : ℝ) ^ ε * Sec3.paramT (N : ℝ) ^ Sec3.delta := by
    have hMsh_le : M_sh ≤ N := le_trans (le_trans (le_max_right 1 M_sh) (le_max_right _ _)) hN
    have hN_sh : W_w ^ ((100 : ℝ) / 99) ≤ (N : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast hMsh_le)
    have hW_le : W_w ≤ (N : ℝ) ^ ((99 : ℝ) / 100) := by
      calc W_w = (W_w ^ ((100 : ℝ) / 99)) ^ ((99 : ℝ) / 100) := by
            rw [← Real.rpow_mul hWw_pos.le]; norm_num
        _ ≤ (N : ℝ) ^ ((99 : ℝ) / 100) := Real.rpow_le_rpow (by positivity) hN_sh (by norm_num)
    have hshift_half : ∀ p ∈ F, -((N : ℝ) / 2) ≤ ((Sec5b.tag w p).eval (2 * x) y : ℝ) := by
      intro p hp
      have hvalid := Sec3.swapped_valid v₀ hv₀ j P (N : ℝ) p hp
      have hq_nonneg : (0 : ℝ) ≤ ((Sec5b.tag w p).form.eval (2 * x) y : ℝ) := by
        exact_mod_cast eval_nonneg_of_isValid hvalid (2 * x) y
      have hsh_le : ((Sec5b.tag w p).shift : ℝ) ≤ (N : ℝ) / 2 := by
        have h1 := shift_le_of_mem_familyPairs w P hN_ge_one hp
        have h2 : 16 * (∑ k : Fin 4, |(w k : ℝ)|) ≤ W_w / 2 := by
          dsimp only [W_w]; linarith
        have h3 : (N : ℝ) ^ ((99 : ℝ) / 100) * Sec3.paramT (N : ℝ) = (N : ℝ) := by
          unfold Sec3.paramT
          rw [← Real.rpow_add hN_pos]
          norm_num
        calc ((Sec5b.tag w p).shift : ℝ)
            ≤ 16 * (∑ k : Fin 4, |(w k : ℝ)|) * Sec3.paramT (N : ℝ) := h1
          _ ≤ (W_w / 2) * Sec3.paramT (N : ℝ) := mul_le_mul_of_nonneg_right h2 hT_pos.le
          _ ≤ ((N : ℝ) ^ ((99 : ℝ) / 100) / 2) * Sec3.paramT (N : ℝ) :=
              mul_le_mul_of_nonneg_right (by linarith) hT_pos.le
          _ = ((N : ℝ) ^ ((99 : ℝ) / 100) * Sec3.paramT (N : ℝ)) / 2 := by ring
          _ = (N : ℝ) / 2 := by rw [h3]
      change -((N : ℝ) / 2) ≤ (((Sec5b.tag w p).form.eval (2 * x) y - (Sec5b.tag w p).shift : ℤ) : ℝ)
      rw [Int.cast_sub]
      linarith
    have hpt_neg : ∀ n ∈ S_neg, ‖majorTermXY w P (N : ℝ) x y n‖ ≤
        (16 / 9 : ℝ) * (N : ℝ) * (F.card : ℝ) * (1 / (n.natAbs : ℝ) ^ 2) := by
      intro n hn
      have hn_lt : n < -(N : ℤ) := (Finset.mem_filter.mp hn).2
      have hnat_eq : (n : ℝ) = -(n.natAbs : ℝ) := by
        have hZ : n = -(n.natAbs : ℤ) := by omega
        exact_mod_cast hZ
      have hnat_gt_N : (N : ℝ) < (n.natAbs : ℝ) := by exact_mod_cast (by omega : N < n.natAbs)
      have hnat_pos : (0 : ℝ) < (n.natAbs : ℝ) := by linarith
      have hsum_hat : ∑ p ∈ F,
          Sec3.hatFnFT ((((Sec5b.tag w p).eval (2 * x) y - n : ℤ) : ℝ) * (P.K₀ (N : ℝ) / (N : ℝ))) ≤
          (F.card : ℝ) * ((4 * (N : ℝ) ^ 2 / (9 * P.K₀ (N : ℝ) ^ 2)) * (1 / (n.natAbs : ℝ) ^ 2)) := by
        calc ∑ p ∈ F, _
            ≤ ∑ _p ∈ F, ((4 * (N : ℝ) ^ 2 / (9 * P.K₀ (N : ℝ) ^ 2)) * (1 / (n.natAbs : ℝ) ^ 2)) := by
              refine Finset.sum_le_sum fun p hp => ?_
              have hdiff_lo : (n.natAbs : ℝ) / 2 ≤
                  (((Sec5b.tag w p).eval (2 * x) y - n : ℤ) : ℝ) := by
                rw [Int.cast_sub, hnat_eq]
                linarith [hshift_half p hp]
              have harg_lo : ((n.natAbs : ℝ) / 2) * (P.K₀ (N : ℝ) / (N : ℝ)) ≤
                  (((Sec5b.tag w p).eval (2 * x) y - n : ℤ) : ℝ) * (P.K₀ (N : ℝ) / (N : ℝ)) :=
                mul_le_mul_of_nonneg_right hdiff_lo (by positivity)
              have harg_pos : 0 < (((Sec5b.tag w p).eval (2 * x) y - n : ℤ) : ℝ) * (P.K₀ (N : ℝ) / (N : ℝ)) :=
                lt_of_lt_of_le (by positivity) harg_lo
              have hsq_le : (((n.natAbs : ℝ) / 2) * (P.K₀ (N : ℝ) / (N : ℝ))) ^ 2 ≤
                  ((((Sec5b.tag w p).eval (2 * x) y - n : ℤ) : ℝ) * (P.K₀ (N : ℝ) / (N : ℝ))) ^ 2 :=
                pow_le_pow_left₀ (by positivity) harg_lo 2
              calc Sec3.hatFnFT _
                  ≤ 1 / (9 * ((((Sec5b.tag w p).eval (2 * x) y - n : ℤ) : ℝ) * (P.K₀ (N : ℝ) / (N : ℝ))) ^ 2) :=
                    hatFnFT_le_inv_nine_mul_sq harg_pos.ne'
                _ ≤ 1 / (9 * (((n.natAbs : ℝ) / 2) * (P.K₀ (N : ℝ) / (N : ℝ))) ^ 2) :=
                    one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hsq_le (by norm_num))
                _ = (4 * (N : ℝ) ^ 2 / (9 * P.K₀ (N : ℝ) ^ 2)) * (1 / (n.natAbs : ℝ) ^ 2) := by
                    field_simp [hN_pos.ne', hK0_pos.ne', hnat_pos.ne']; ring
          _ = (F.card : ℝ) * ((4 * (N : ℝ) ^ 2 / (9 * P.K₀ (N : ℝ) ^ 2)) * (1 / (n.natAbs : ℝ) ^ 2)) := by simp
      have hK0_def : P.K₀ (N : ℝ) = P.Q₀ (N : ℝ) ^ 2 := rfl
      calc ‖majorTermXY w P (N : ℝ) x y n‖
          ≤ 4 * P.Q₀ (N : ℝ) ^ 2 * (P.K₀ (N : ℝ) / (N : ℝ)) *
              ((F.card : ℝ) * ((4 * (N : ℝ) ^ 2 / (9 * P.K₀ (N : ℝ) ^ 2)) * (1 / (n.natAbs : ℝ) ^ 2))) :=
            le_trans (norm_majorTermXY_le_sum_hatFnFT w P hN_ge_one x y n)
              (mul_le_mul_of_nonneg_left hsum_hat (by positivity))
        _ = (16 / 9 : ℝ) * (N : ℝ) * (F.card : ℝ) * (1 / (n.natAbs : ℝ) ^ 2) := by
            rw [← hK0_def]; field_simp [hN_pos.ne', hK0_pos.ne']; ring
    let R_neg : ℕ := S_neg.sup Int.natAbs
    have hsum_inv : ∑ n ∈ S_neg, (1 : ℝ) / (n.natAbs : ℝ) ^ 2 ≤ 1 / (N : ℝ) := by
      have hinj : Set.InjOn Int.natAbs (S_neg : Set ℤ) := by
        intro a ha b hb hab
        have ha_lt : a < -(N : ℤ) := (Finset.mem_filter.mp ha).2
        have hb_lt : b < -(N : ℤ) := (Finset.mem_filter.mp hb).2
        omega
      have himg : S_neg.image Int.natAbs ⊆ Finset.Icc (N + 1) R_neg := by
        intro m hm
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
        have hn_lt : n < -(N : ℤ) := (Finset.mem_filter.mp hn).2
        exact Finset.mem_Icc.mpr ⟨by omega, Finset.le_sup (f := Int.natAbs) hn⟩
      calc ∑ n ∈ S_neg, (1 : ℝ) / (n.natAbs : ℝ) ^ 2
          = ∑ m ∈ S_neg.image Int.natAbs, (1 : ℝ) / (m : ℝ) ^ 2 :=
            (Finset.sum_image (f := fun m : ℕ => (1 : ℝ) / (m : ℝ) ^ 2) hinj).symm
        _ ≤ ∑ m ∈ Finset.Icc (N + 1) R_neg, (1 : ℝ) / (m : ℝ) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => by positivity
        _ ≤ 1 / (((N + 1 : ℕ) : ℝ) - 1) := sum_inv_sq_Icc_le (N + 1) R_neg (by omega)
        _ = 1 / (N : ℝ) := by push_cast; ring
    calc ∑ n ∈ S_neg, ‖majorTermXY w P (N : ℝ) x y n‖
        ≤ ∑ n ∈ S_neg, ((16 / 9 : ℝ) * (N : ℝ) * (F.card : ℝ) * (1 / (n.natAbs : ℝ) ^ 2)) :=
          Finset.sum_le_sum hpt_neg
      _ = ((16 / 9 : ℝ) * (N : ℝ) * (F.card : ℝ)) * ∑ n ∈ S_neg, (1 : ℝ) / (n.natAbs : ℝ) ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ ((16 / 9 : ℝ) * (N : ℝ) * (F.card : ℝ)) * (1 / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_inv (by positivity)
      _ = (16 / 9 : ℝ) * (F.card : ℝ) := by field_simp [hN_pos.ne']
      _ ≤ 2 * (C_F * Sec3.paramT (N : ℝ) ^ Sec3.delta) := by
          have h1 : (16 / 9 : ℝ) * (F.card : ℝ) ≤ 2 * (F.card : ℝ) := by
            linarith [Nat.cast_nonneg (α := ℝ) F.card]
          exact le_trans h1 (mul_le_mul_of_nonneg_left hF_le (by norm_num))
      _ ≤ (N : ℝ) ^ ε * (2 * C_F * Sec3.paramT (N : ℝ) ^ Sec3.delta) := by
          calc 2 * (C_F * Sec3.paramT (N : ℝ) ^ Sec3.delta)
              = 1 * (2 * C_F * Sec3.paramT (N : ℝ) ^ Sec3.delta) := by ring
            _ ≤ (N : ℝ) ^ ε * (2 * C_F * Sec3.paramT (N : ℝ) ^ Sec3.delta) :=
                mul_le_mul_of_nonneg_right hNε_ge1 (by positivity)
      _ = 2 * C_F * (N : ℝ) ^ ε * Sec3.paramT (N : ℝ) ^ Sec3.delta := by ring
  -- Combine all 3 parts
  have hcomb : ∑ n ∈ S, ‖majorTermXY w P (N : ℝ) x y n‖ ≤
      ∑ n ∈ S₀, ‖majorTermXY w P (N : ℝ) x y n‖ +
      (∑ n ∈ S_mid, ‖majorTermXY w P (N : ℝ) x y n‖ +
       ∑ n ∈ S_neg, ‖majorTermXY w P (N : ℝ) x y n‖) := by
    have h1 : ∑ n ∈ S, ‖majorTermXY w P (N : ℝ) x y n‖ ≤
        ∑ n ∈ S₀ ∪ (S_mid ∪ S_neg), ‖majorTermXY w P (N : ℝ) x y n‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ => norm_nonneg _
    have hu1 := Finset.sum_union_inter (s₁ := S₀) (s₂ := S_mid ∪ S_neg)
      (f := fun n => ‖majorTermXY w P (N : ℝ) x y n‖)
    have hu2 := Finset.sum_union_inter (s₁ := S_mid) (s₂ := S_neg)
      (f := fun n => ‖majorTermXY w P (N : ℝ) x y n‖)
    have hi1 : 0 ≤ ∑ n ∈ S₀ ∩ (S_mid ∪ S_neg), ‖majorTermXY w P (N : ℝ) x y n‖ :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hi2 : 0 ≤ ∑ n ∈ S_mid ∩ S_neg, ‖majorTermXY w P (N : ℝ) x y n‖ :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith only [h1, hu1, hu2, hi1, hi2]
  linarith only [hcomb, hpart0, hpart_mid, hpart_neg]

end Sec6bDiffHelpers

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
  intro w
  obtain ⟨C₁, hC₁, N₁, hN₁, hmaj⟩ := sum_norm_majorTermXY_le v₀ hv₀ j P hP hgap ε hε
  refine ⟨9 * C₁, by positivity, fun Υ => ?_⟩
  obtain ⟨N₂, hN₂, htail⟩ := sum_divWeightSum_tail_le Υ P
  refine ⟨max N₁ N₂, le_trans hN₁ (le_max_left _ _), fun N hN S hS => ?_⟩
  have hN_ge1 : 1 ≤ N := le_trans (le_trans hN₁ (le_max_left _ _)) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hT_pos : 0 < Sec3.paramT (N : ℝ) := Real.rpow_pos_of_pos hN_pos _
  let X : ℝ := Sec3.paramX (N : ℝ)
  let U : ℝ := P.U (N : ℝ)
  have hX_pos : 0 < X := Real.rpow_pos_of_pos hN_pos _
  have hFw : descartesForm w = 0 := swapCoord_descartesForm_zero hv₀.1 j
  let B : ℤ := ⌈2 * X⌉ + 1
  have hB : 2 * X ≤ (B : ℝ) := by dsimp only [B]; push_cast; linarith [Int.le_ceil (2 * X)]
  let box : Finset (ℤ × ℤ) := Finset.Icc 1 B ×ˢ Finset.Icc 1 B
  have hbox_supp : ∀ xy : ℤ × ℤ,
      Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) ≠ 0 →
      xy ∈ box ∧
        2 * (xy.1 : ℝ) ∈ Set.Icc X (2 * X) ∧
        (xy.2 : ℝ) ∈ Set.Icc X (2 * X) ∧
        1 ≤ xy.2.natAbs ∧ xy.2.natAbs ≤ ⌊2 * X⌋₊ := by
    intro xy hmul
    have hx := sw_mem_Icc Υ (left_ne_zero_of_mul hmul)
    have hy := sw_mem_Icc Υ (right_ne_zero_of_mul hmul)
    have hx1 : X ≤ 2 * (xy.1 : ℝ) := by have := (le_div_iff₀ hX_pos).mp hx.1; linarith
    have hx2 : 2 * (xy.1 : ℝ) ≤ 2 * X := (div_le_iff₀ hX_pos).mp hx.2
    have hy1 : X ≤ (xy.2 : ℝ) := by have := (le_div_iff₀ hX_pos).mp hy.1; linarith
    have hy2 : (xy.2 : ℝ) ≤ 2 * X := (div_le_iff₀ hX_pos).mp hy.2
    have hxZ1 : 1 ≤ xy.1 := by
      have : (0 : ℤ) < xy.1 := by exact_mod_cast (by linarith : (0 : ℝ) < (xy.1 : ℝ))
      omega
    have hyZ1 : 1 ≤ xy.2 := by
      have : (0 : ℤ) < xy.2 := by exact_mod_cast (by linarith : (0 : ℝ) < (xy.2 : ℝ))
      omega
    have hy_nat : (xy.2.natAbs : ℝ) = (xy.2 : ℝ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg (by omega)]
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hxZ1, by exact_mod_cast (by linarith : (xy.1 : ℝ) ≤ (B : ℝ))⟩,
            Finset.mem_Icc.mpr ⟨hyZ1, by exact_mod_cast (by linarith : (xy.2 : ℝ) ≤ (B : ℝ))⟩⟩,
            ⟨hx1, hx2⟩, ⟨hy1, hy2⟩, by omega, Nat.le_floor (by rw [hy_nat]; exact hy2)⟩
  let tailCnt : ℤ × ℤ → ℝ := fun xy =>
    ∑ u ∈ Finset.Icc ⌈U⌉₊ ⌊2 * X⌋₊, if (u : ℤ) ∣ 2 * xy.1 ∧ (u : ℤ) ∣ xy.2 then (1 : ℝ) else 0
  have hdiff_n : ∀ n : ℤ,
      ‖Sec3.MN w Υ P (N : ℝ) n - Sec3.MNU w Υ P (N : ℝ) n‖ ≤
      ∑ xy ∈ box,
        Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) * tailCnt xy *
          ‖majorTermXY w P (N : ℝ) xy.1 xy.2 n‖ := by
    intro n
    rw [MN_eq_finsum_majorTermXY w hFw Υ P hN_pos n,
      MNU_eq_finsum_majorTermXY w hFw Υ P hN_pos n]
    have h1 : (∑ᶠ xy : ℤ × ℤ, if Int.gcd (2 * xy.1) xy.2 = 1 then
          ((Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) : ℝ) : ℂ) *
            majorTermXY w P (N : ℝ) xy.1 xy.2 n else 0) =
        ∑ xy ∈ box, if Int.gcd (2 * xy.1) xy.2 = 1 then
          ((Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) : ℝ) : ℂ) *
            majorTermXY w P (N : ℝ) xy.1 xy.2 n else 0 := by
      apply finsum_eq_sum_of_support_subset
      intro xy hxy
      rw [Function.mem_support] at hxy
      exact Finset.mem_coe.mpr (hbox_supp xy fun h0 => hxy (by simp [h0])).1
    have h2 : (∑ᶠ xy : ℤ × ℤ,
          ((Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) *
            ∑ u ∈ (Int.gcd (2 * xy.1) xy.2).divisors with ((u : ℕ) : ℝ) < U,
              (ArithmeticFunction.moebius u : ℝ) : ℝ) : ℂ) *
            majorTermXY w P (N : ℝ) xy.1 xy.2 n) =
        ∑ xy ∈ box,
          ((Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) *
            ∑ u ∈ (Int.gcd (2 * xy.1) xy.2).divisors with ((u : ℕ) : ℝ) < U,
              (ArithmeticFunction.moebius u : ℝ) : ℝ) : ℂ) *
            majorTermXY w P (N : ℝ) xy.1 xy.2 n := by
      apply finsum_eq_sum_of_support_subset
      intro xy hxy
      rw [Function.mem_support] at hxy
      exact Finset.mem_coe.mpr (hbox_supp xy fun h0 => hxy (by simp [h0])).1
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun xy _ => ?_)
    by_cases hw : Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) = 0
    · simp [hw]
    · obtain ⟨_, _, _, hy1, hyle⟩ := hbox_supp xy hw
      let g : ℕ := Int.gcd (2 * xy.1) xy.2
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
      have hg_le : g ≤ ⌊2 * X⌋₊ := le_trans (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)) hyle
      have hsub_term :
          (if g = 1 then ((Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) : ℝ) : ℂ) *
              majorTermXY w P (N : ℝ) xy.1 xy.2 n else 0) -
          ((Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) *
            ∑ u ∈ g.divisors with ((u : ℕ) : ℝ) < U, (ArithmeticFunction.moebius u : ℝ) : ℝ) : ℂ) *
              majorTermXY w P (N : ℝ) xy.1 xy.2 n =
          ((Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) *
            ((if g = 1 then (1 : ℝ) else 0) -
              ∑ u ∈ g.divisors with ((u : ℕ) : ℝ) < U, (ArithmeticFunction.moebius u : ℝ)) : ℝ) : ℂ) *
            majorTermXY w P (N : ℝ) xy.1 xy.2 n := by
        split_ifs <;> push_cast <;> ring
      rw [hsub_term, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (mul_nonneg (Υ.nonneg _) (Υ.nonneg _))]
      have hmob_tail : |(if g = 1 then (1 : ℝ) else 0) -
          ∑ u ∈ g.divisors with ((u : ℕ) : ℝ) < U, (ArithmeticFunction.moebius u : ℝ)| ≤
          tailCnt xy := by
        have hfull : (if g = 1 then (1 : ℝ) else 0) =
            ∑ u ∈ g.divisors, (ArithmeticFunction.moebius u : ℝ) := by
          have hz := sum_moebius_divisors_eq g
          have hcast : ((∑ u ∈ g.divisors, (ArithmeticFunction.moebius u : ℤ) : ℤ) : ℝ) =
              ((if g = 1 then (1 : ℤ) else 0 : ℤ) : ℝ) := by rw [hz]
          rw [Int.cast_sum] at hcast
          simpa only [apply_ite (Int.cast : ℤ → ℝ), Int.cast_one, Int.cast_zero] using hcast.symm
        rw [hfull, ← Finset.sum_filter_add_sum_filter_not g.divisors (fun u => ((u : ℕ) : ℝ) < U),
          add_sub_cancel_left]
        have hsub_u : g.divisors.filter (fun u => ¬ ((u : ℕ) : ℝ) < U) ⊆
            (Finset.Icc ⌈U⌉₊ ⌊2 * X⌋₊).filter (fun u => (u : ℤ) ∣ 2 * xy.1 ∧ (u : ℤ) ∣ xy.2) := by
          intro u hu
          simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc, Int.natCast_dvd] at hu ⊢
          have hgeU : U ≤ (u : ℝ) := le_of_not_gt hu.2
          have hceil : ⌈U⌉₊ ≤ u := Nat.ceil_le.mpr hgeU
          have hule : u ≤ ⌊2 * X⌋₊ := le_trans (Nat.le_of_dvd hg_pos hu.1.1) hg_le
          have h2 := Nat.dvd_gcd_iff.mp hu.1.1
          exact ⟨⟨hceil, hule⟩, h2.1, h2.2⟩
        calc |∑ u ∈ g.divisors with ¬ ((u : ℕ) : ℝ) < U, (ArithmeticFunction.moebius u : ℝ)|
            ≤ ∑ u ∈ g.divisors with ¬ ((u : ℕ) : ℝ) < U, |(ArithmeticFunction.moebius u : ℝ)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ u ∈ g.divisors with ¬ ((u : ℕ) : ℝ) < U, (1 : ℝ) :=
              Finset.sum_le_sum fun u _ => abs_moebius_le_one u
          _ ≤ ∑ _u ∈ (Finset.Icc ⌈U⌉₊ ⌊2 * X⌋₊).filter
                (fun u : ℕ => (u : ℤ) ∣ 2 * xy.1 ∧ (u : ℤ) ∣ xy.2), (1 : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_u fun _ _ _ => zero_le_one
          _ = tailCnt xy := by dsimp only [tailCnt]; rw [Finset.sum_filter]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hmob_tail (mul_nonneg (Υ.nonneg _) (Υ.nonneg _))) (norm_nonneg _)
  have hweight_sum :
      ∑ xy ∈ box, Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) * tailCnt xy =
      ∑ u ∈ Finset.Icc ⌈U⌉₊ ⌊2 * X⌋₊, divWeightSum Υ X u := by
    have hdiv_eq : ∀ u ∈ Finset.Icc ⌈U⌉₊ ⌊2 * X⌋₊,
        divWeightSum Υ X u = ∑ xy ∈ box,
          if (u : ℤ) ∣ 2 * xy.1 ∧ (u : ℤ) ∣ xy.2 then
            Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) else 0 := by
      intro u _
      unfold divWeightSum
      apply finsum_eq_sum_of_support_subset
      intro xy hxy
      rw [Function.mem_support] at hxy
      exact Finset.mem_coe.mpr (hbox_supp xy fun h0 => hxy (by simp [h0])).1
    rw [Finset.sum_congr rfl hdiv_eq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun xy _ => ?_
    dsimp only [tailCnt]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
  calc ∑ n ∈ S, ‖Sec3.MN w Υ P (N : ℝ) n - Sec3.MNU w Υ P (N : ℝ) n‖
      ≤ ∑ n ∈ S, ∑ xy ∈ box,
          Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) * tailCnt xy *
            ‖majorTermXY w P (N : ℝ) xy.1 xy.2 n‖ :=
        Finset.sum_le_sum fun n _ => hdiff_n n
    _ = ∑ xy ∈ box, (Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) * tailCnt xy) *
          ∑ n ∈ S, ‖majorTermXY w P (N : ℝ) xy.1 xy.2 n‖ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun xy _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ xy ∈ box, (Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) * tailCnt xy) *
          (C₁ * (N : ℝ) ^ ε * Sec3.paramT (N : ℝ) ^ Sec3.delta) := by
        refine Finset.sum_le_sum fun xy _ => ?_
        by_cases hw : Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) = 0
        · simp [hw]
        · obtain ⟨_, hx, hy, _, _⟩ := hbox_supp xy hw
          have htc0 : 0 ≤ tailCnt xy :=
            Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
          exact mul_le_mul_of_nonneg_left
            (hmaj N (le_trans (le_max_left _ _) hN) xy.1 xy.2 hx hy S hS)
            (mul_nonneg (mul_nonneg (Υ.nonneg _) (Υ.nonneg _)) htc0)
    _ = (∑ xy ∈ box, Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) * tailCnt xy) *
          (C₁ * (N : ℝ) ^ ε * Sec3.paramT (N : ℝ) ^ Sec3.delta) := (Finset.sum_mul _ _ _).symm
    _ = (∑ u ∈ Finset.Icc ⌈U⌉₊ ⌊2 * X⌋₊, divWeightSum Υ X u) *
          (C₁ * (N : ℝ) ^ ε * Sec3.paramT (N : ℝ) ^ Sec3.delta) := by rw [hweight_sum]
    _ ≤ (9 * X ^ 2 / U) * (C₁ * (N : ℝ) ^ ε * Sec3.paramT (N : ℝ) ^ Sec3.delta) :=
        mul_le_mul_of_nonneg_right (htail N (le_trans (le_max_right _ _) hN)) (by positivity)
    _ = (9 * C₁) * (N : ℝ) ^ ε * X ^ 2 / U * Sec3.paramT (N : ℝ) ^ Sec3.delta := by ring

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
  intro w
  classical
  let uExp : ℝ := (Sec3.delta - P.Θ₁) * P.η₀ ^ 2 / 200000
  have huExp_pos : 0 < uExp := by
    have h1 : 0 < Sec3.delta - P.Θ₁ := sub_pos.mpr P.Θ₁_lt_delta
    have h2 : 0 < P.η₀ ^ 2 := sq_pos_of_pos P.η₀_pos
    positivity
  let ε : ℝ := uExp / 4
  have hε_pos : 0 < ε := by positivity
  let η : ℝ := uExp / 2
  have hη_pos : 0 < η := by positivity
  obtain ⟨c₁, hc₁, h61⟩ := theorem_6_1 v₀ hv₀ j P hP hgap
  obtain ⟨c_s, _, hc_s, _, h68⟩ := eq_6_8 v₀ hv₀ j ε hε_pos
  obtain ⟨C_diff, hC_diff, hdiff⟩ := sum_norm_MN_sub_MNU_band_le v₀ hv₀ j P hP hgap ε hε_pos
  refine ⟨η, c₁ / 2, 2 * C_diff / (c₁ * c_s), hη_pos, by positivity, by positivity, fun Υ => ?_⟩
  obtain ⟨N₁, hN₁, h61_N⟩ := h61 Υ
  obtain ⟨N₂, hN₂, hdiff_N⟩ := hdiff Υ
  refine ⟨max N₁ N₂, le_trans hN₁ (le_max_left _ _), fun N hN => ?_⟩
  have hN_ge1 : 1 ≤ N := le_trans (le_trans hN₁ (le_max_left _ _)) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hT_pos : 0 < Sec3.paramT (N : ℝ) := Real.rpow_pos_of_pos hN_pos _
  have hU_eq : P.U (N : ℝ) = (N : ℝ) ^ uExp := by
    unfold Sec3.CircleParams.U Sec3.CircleParams.Q₀ Sec3.paramT
    rw [← Real.rpow_mul hN_pos.le, ← Real.rpow_mul hN_pos.le]
    congr 1; dsimp only [uExp]; ring
  let B : Finset ℤ := Finset.Ioo ((N : ℤ) / 2) (N : ℤ)
  let E : Finset ℤ := B.filter fun n =>
    n ∈ Sec3.e4Admissible w ∧
      (Sec3.MNU w Υ P (N : ℝ) n).re <
        (c₁ / 2) * singularSeries w n * Sec3.paramT (N : ℝ) ^ (Sec3.delta - 1)
  have hset_eq : {n : ℤ | Sec3.band N n ∧ n ∈ Sec3.e4Admissible w ∧
      (Sec3.MNU w Υ P (N : ℝ) n).re <
        (c₁ / 2) * singularSeries w n * Sec3.paramT (N : ℝ) ^ (Sec3.delta - 1)} = (E : Set ℤ) := by
    ext n
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, E, Finset.mem_filter, B, mem_Ioo_iff_band]
  unfold Sec3.lower
  rw [hset_eq, Set.ncard_coe_finset]
  let thresh : ℝ := (c₁ * c_s / 2) * (N : ℝ) ^ (-ε) * Sec3.paramT (N : ℝ) ^ (Sec3.delta - 1)
  have hthresh_pos : 0 < thresh := by positivity
  have hpt : ∀ n ∈ E, thresh ≤ ‖Sec3.MN w Υ P (N : ℝ) n - Sec3.MNU w Υ P (N : ℝ) n‖ := by
    intro n hn
    have ⟨hnB, hadm, hlt⟩ := Finset.mem_filter.mp hn
    have hband : Sec3.band N n := (mem_Ioo_iff_band N n).mp hnB
    have hlo61 := h61_N N (le_trans (le_max_left _ _) hN) n hband hadm
    have hS_lo := (h68 N n hband hadm).1
    have hre_le : (c₁ / 2) * singularSeries w n * Sec3.paramT (N : ℝ) ^ (Sec3.delta - 1) ≤
        (Sec3.MN w Υ P (N : ℝ) n - Sec3.MNU w Υ P (N : ℝ) n).re := by
      rw [Complex.sub_re]; linarith
    have hnorm : (Sec3.MN w Υ P (N : ℝ) n - Sec3.MNU w Υ P (N : ℝ) n).re ≤
        ‖Sec3.MN w Υ P (N : ℝ) n - Sec3.MNU w Υ P (N : ℝ) n‖ :=
      le_trans (le_abs_self _) (Complex.abs_re_le_norm _)
    calc thresh
        = (c₁ / 2) * (c_s * (N : ℝ) ^ (-ε)) * Sec3.paramT (N : ℝ) ^ (Sec3.delta - 1) := by
          dsimp only [thresh]; ring
      _ ≤ (c₁ / 2) * singularSeries w n * Sec3.paramT (N : ℝ) ^ (Sec3.delta - 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS_lo (by positivity)) (by positivity)
      _ ≤ ‖Sec3.MN w Υ P (N : ℝ) n - Sec3.MNU w Υ P (N : ℝ) n‖ := le_trans hre_le hnorm
  have hcheb : (E.card : ℝ) * thresh ≤
      C_diff * (N : ℝ) ^ ε * Sec3.paramX (N : ℝ) ^ 2 / P.U (N : ℝ) *
        Sec3.paramT (N : ℝ) ^ Sec3.delta := by
    calc (E.card : ℝ) * thresh
        = ∑ _n ∈ E, thresh := by simp
      _ ≤ ∑ n ∈ E, ‖Sec3.MN w Υ P (N : ℝ) n - Sec3.MNU w Υ P (N : ℝ) n‖ := Finset.sum_le_sum hpt
      _ ≤ ∑ n ∈ B, ‖Sec3.MN w Υ P (N : ℝ) n - Sec3.MNU w Υ P (N : ℝ) n‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => norm_nonneg _
      _ ≤ C_diff * (N : ℝ) ^ ε * Sec3.paramX (N : ℝ) ^ 2 / P.U (N : ℝ) *
            Sec3.paramT (N : ℝ) ^ Sec3.delta :=
          hdiff_N N (le_trans (le_max_right _ _) hN)
  have hrhs_eq :
      C_diff * (N : ℝ) ^ ε * Sec3.paramX (N : ℝ) ^ 2 / P.U (N : ℝ) *
        Sec3.paramT (N : ℝ) ^ Sec3.delta =
      (2 * C_diff / (c₁ * c_s) * (N : ℝ) ^ (1 - η)) * thresh := by
    have hXT : Sec3.paramX (N : ℝ) ^ 2 * Sec3.paramT (N : ℝ) ^ Sec3.delta =
        (N : ℝ) * Sec3.paramT (N : ℝ) ^ (Sec3.delta - 1) := by
      have hTX : Sec3.paramT (N : ℝ) * Sec3.paramX (N : ℝ) ^ 2 = (N : ℝ) :=
        Sec3.paramT_mul_paramX_sq hN_pos.le
      rw [Real.rpow_sub hT_pos, Real.rpow_one]
      field_simp [hT_pos.ne']
      nlinarith only [hTX]
    have hNpow : (N : ℝ) ^ ε / (N : ℝ) ^ uExp * (N : ℝ) = (N : ℝ) ^ (1 - η) * (N : ℝ) ^ (-ε) := by
      rw [← Real.rpow_sub hN_pos, ← Real.rpow_add_one hN_pos.ne', ← Real.rpow_add hN_pos]
      congr 1; dsimp only [ε, η]; ring
    rw [hU_eq]
    calc C_diff * (N : ℝ) ^ ε * Sec3.paramX (N : ℝ) ^ 2 / (N : ℝ) ^ uExp *
            Sec3.paramT (N : ℝ) ^ Sec3.delta
        = C_diff * ((N : ℝ) ^ ε / (N : ℝ) ^ uExp) *
            (Sec3.paramX (N : ℝ) ^ 2 * Sec3.paramT (N : ℝ) ^ Sec3.delta) := by ring
      _ = C_diff * ((N : ℝ) ^ ε / (N : ℝ) ^ uExp * (N : ℝ)) *
            Sec3.paramT (N : ℝ) ^ (Sec3.delta - 1) := by rw [hXT]; ring
      _ = C_diff * ((N : ℝ) ^ (1 - η) * (N : ℝ) ^ (-ε)) *
            Sec3.paramT (N : ℝ) ^ (Sec3.delta - 1) := by rw [hNpow]
      _ = (2 * C_diff / (c₁ * c_s) * (N : ℝ) ^ (1 - η)) * thresh := by
          dsimp only [thresh]; field_simp [hc₁.ne', hc_s.ne']
  rw [hrhs_eq] at hcheb
  exact le_of_mul_le_mul_right hcheb hthresh_pos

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
  obtain ⟨P, hP, _, _, _, hgap⟩ := choose_exponents Sec5a.sec5Params Sec5a.sec5Params_chosen
  obtain ⟨Υ⟩ := Sec3.exists_smoothWeight
  have hex_pos : ∃ t₀ : ℝ, 0 < Υ t₀ := by
    by_contra h
    push Not at h
    have hzero : ∀ x : ℝ, Υ x = 0 := fun x => le_antisymm (h x) (Υ.nonneg x)
    have hint : (∫ x : ℝ, Υ x) = 0 := by simp_rw [hzero]; exact MeasureTheory.integral_zero _ _
    linarith [Υ.integral_eq_one]
  obtain ⟨t₀, ht₀⟩ := hex_pos
  have hopen : IsOpen {t : ℝ | 0 < Υ t} := isOpen_lt continuous_const Υ.contDiff.continuous
  obtain ⟨δ₀, hδ₀_pos, hball⟩ := Metric.isOpen_iff.mp hopen t₀ ht₀
  obtain ⟨c_lo, hc_lo, N₁, hN₁, hmaj⟩ :=
    majorTermXY_coprime_lower fig1Root fig1Root_isPrimitiveRootQuadruple 3 P hP hgap
  rw [Sec3.swapCoord_three] at hmaj
  refine ⟨P, Υ, hP, hgap, fig1Root_isPrimitiveRootQuadruple, fun L => ?_⟩
  let e1 : ℝ := 1 / (100 * (1 + P.C))
  have he1_pos : 0 < e1 := by have := P.C_pos; positivity
  let e2 : ℝ := P.C / (100 * (1 + P.C))
  have he2_pos : 0 < e2 := by have := P.C_pos; positivity
  let M_X : ℕ := ⌈(4 / δ₀) ^ ((200 : ℝ) / 99)⌉₊
  let M_T1 : ℕ := ⌈(600 : ℝ) ^ (1 / e1)⌉₊
  let M_T2 : ℕ := ⌈(600 : ℝ) ^ (1 / e2)⌉₊
  let N : ℕ := max (max (L + 1) 1000) (max N₁ (max M_X (max M_T1 M_T2)))
  have hL_lt : L < N := by
    have : L + 1 ≤ N := le_trans (le_max_left _ _) (le_max_left _ _)
    omega
  have h1000 : 1000 ≤ N := le_trans (le_max_right _ _) (le_max_left _ _)
  have hN1_le : N₁ ≤ N := le_trans (le_max_left _ _) (le_max_right _ _)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hT_pos : 0 < Sec3.paramT (N : ℝ) := Real.rpow_pos_of_pos hN_pos _
  let X : ℝ := Sec3.paramX (N : ℝ)
  have hX_pos : 0 < X := Real.rpow_pos_of_pos hN_pos _
  have hX_gt : 4 / δ₀ ≤ X := by
    have hMX_le : M_X ≤ N :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have hN_MX : (4 / δ₀) ^ ((200 : ℝ) / 99) ≤ (N : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast hMX_le)
    calc 4 / δ₀ = ((4 / δ₀) ^ ((200 : ℝ) / 99)) ^ ((99 : ℝ) / 200) := by
          rw [← Real.rpow_mul (by positivity)]; norm_num
      _ ≤ (N : ℝ) ^ ((99 : ℝ) / 200) := Real.rpow_le_rpow (by positivity) hN_MX (by norm_num)
  have hT1_ge : 600 ≤ P.T₁ (N : ℝ) := by
    have hMT1_le : M_T1 ≤ N :=
      le_trans (le_max_left _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    have hN_T1 : (600 : ℝ) ^ (1 / e1) ≤ (N : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast hMT1_le)
    have hT1_eq : P.T₁ (N : ℝ) = (N : ℝ) ^ e1 := by
      unfold Sec3.CircleParams.T₁ Sec3.paramT
      rw [← Real.rpow_mul hN_pos.le]
      congr 1; dsimp only [e1]; field_simp [show (1 + P.C) ≠ 0 by linarith [P.C_pos]]
    rw [hT1_eq]
    calc (600 : ℝ) = ((600 : ℝ) ^ (1 / e1)) ^ e1 := by
          rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel he1_pos.ne', Real.rpow_one]
      _ ≤ (N : ℝ) ^ e1 := Real.rpow_le_rpow (by positivity) hN_T1 he1_pos.le
  have hT2_ge : 600 ≤ P.T₂ (N : ℝ) := by
    have hMT2_le : M_T2 ≤ N :=
      le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    have hN_T2 : (600 : ℝ) ^ (1 / e2) ≤ (N : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast hMT2_le)
    have hT2_eq : P.T₂ (N : ℝ) = (N : ℝ) ^ e2 := by
      unfold Sec3.CircleParams.T₂ Sec3.CircleParams.T₁ Sec3.paramT
      rw [← Real.rpow_mul hN_pos.le, ← Real.rpow_mul hN_pos.le]
      congr 1; dsimp only [e2]; field_simp [show (1 + P.C) ≠ 0 by linarith [P.C_pos]]
    rw [hT2_eq]
    calc (600 : ℝ) = ((600 : ℝ) ^ (1 / e2)) ^ e2 := by
          rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel he2_pos.ne', Real.rpow_one]
      _ ≤ (N : ℝ) ^ e2 := Real.rpow_le_rpow (by positivity) hN_T2 he2_pos.le
  let x : ℤ := ⌊t₀ * X / 2⌋
  let y : ℤ := 2 * x + 1
  have hcop : Int.gcd (2 * x) y = 1 := by
    apply Nat.dvd_one.mp
    have h1 : (Int.gcd (2 * x) y : ℤ) ∣ 2 * x := Int.gcd_dvd_left (2 * x) y
    have h2 : (Int.gcd (2 * x) y : ℤ) ∣ 2 * x + 1 := Int.gcd_dvd_right (2 * x) y
    have hsub : (Int.gcd (2 * x) y : ℤ) ∣ (2 * x + 1) - 2 * x := dvd_sub h2 h1
    rw [add_sub_cancel_left] at hsub
    exact_mod_cast hsub
  have hx_dist : |2 * (x : ℝ) / X - t₀| < δ₀ := by
    have hfl1 : (x : ℝ) ≤ t₀ * X / 2 := Int.floor_le _
    have hfl2 : t₀ * X / 2 - 1 < (x : ℝ) := Int.sub_one_lt_floor _
    have h1 : |2 * (x : ℝ) / X - t₀| < 2 / X := by
      rw [abs_lt]
      have hrew : 2 * (x : ℝ) / X - t₀ = (2 * (x : ℝ) - t₀ * X) / X := by
        field_simp [hX_pos.ne']
      rw [hrew]
      constructor
      · rw [show -(2 / X) = (-2) / X by ring]
        exact div_lt_div_of_pos_right (by linarith) hX_pos
      · exact div_lt_div_of_pos_right (by linarith) hX_pos
    have h2 : 2 / X < δ₀ := by
      have h4 : 4 ≤ δ₀ * X := by
        have := (div_le_iff₀ hδ₀_pos).mp hX_gt; linarith
      rw [div_lt_iff₀ hX_pos]; linarith
    linarith
  have hy_dist : |(y : ℝ) / X - t₀| < δ₀ := by
    have hfl1 : (x : ℝ) ≤ t₀ * X / 2 := Int.floor_le _
    have hfl2 : t₀ * X / 2 - 1 < (x : ℝ) := Int.sub_one_lt_floor _
    have hyR : (y : ℝ) = 2 * (x : ℝ) + 1 := by dsimp only [y]; push_cast; ring
    have h1 : |(y : ℝ) / X - t₀| < 3 / X := by
      rw [hyR, abs_lt]
      have hrew : (2 * (x : ℝ) + 1) / X - t₀ = (2 * (x : ℝ) + 1 - t₀ * X) / X := by
        field_simp [hX_pos.ne']
      rw [hrew]
      constructor
      · rw [show -(3 / X) = (-3) / X by ring]
        exact div_lt_div_of_pos_right (by linarith) hX_pos
      · exact div_lt_div_of_pos_right (by linarith) hX_pos
    have h2 : 3 / X < δ₀ := by
      have h4 : 4 ≤ δ₀ * X := by
        have := (div_le_iff₀ hδ₀_pos).mp hX_gt; linarith
      rw [div_lt_iff₀ hX_pos]; linarith
    linarith
  have hΥx : 0 < Υ (2 * (x : ℝ) / X) := hball (by rwa [Metric.mem_ball, Real.dist_eq])
  have hΥy : 0 < Υ ((y : ℝ) / X) := hball (by rwa [Metric.mem_ball, Real.dist_eq])
  have hx_box : 2 * (x : ℝ) ∈ Set.Icc X (2 * X) := by
    obtain ⟨h1, h2⟩ := sw_mem_Icc Υ hΥx.ne'
    exact ⟨by have := (le_div_iff₀ hX_pos).mp h1; linarith, (div_le_iff₀ hX_pos).mp h2⟩
  have hy_box : (y : ℝ) ∈ Set.Icc X (2 * X) := by
    obtain ⟨h1, h2⟩ := sw_mem_Icc Υ hΥy.ne'
    exact ⟨by have := (le_div_iff₀ hX_pos).mp h1; linarith, (div_le_iff₀ hX_pos).mp h2⟩
  let qm : ℤ := (N : ℤ) / 36
  let n : ℤ := 24 * qm + 28
  have hband : Sec3.band N n := by
    rw [← mem_Ioo_iff_band, Finset.mem_Ioo]
    have hqm : 36 * qm ≤ (N : ℤ) ∧ (N : ℤ) < 36 * qm + 36 := by dsimp only [qm]; omega
    have hNbig : (1000 : ℤ) ≤ (N : ℤ) := by exact_mod_cast h1000
    dsimp only [n]; omega
  have hadm : n ∈ Sec3.e4Admissible fig1Root := by
    have h := Sec3.mod24_mem_e4Admissible fig1Root fig1Root_isPrimitiveRootQuadruple 3 n
    rw [Sec3.swapCoord_three] at h
    have hfig3 : fig1Root 3 = 28 := rfl
    exact h ⟨qm, by rw [hfig3]; change 24 * qm + 28 - 28 = 24 * qm; ring⟩
  have hn_ne : n ≠ 0 := by
    have h1 : (0 : ℝ) < (n : ℝ) := lt_of_le_of_lt (by positivity) hband.1
    intro h0; rw [h0, Int.cast_zero] at h1; exact lt_irrefl 0 h1
  have hS_pos : 0 < singularSeries fig1Root n :=
    (singularSeries_nonneg_and_pos_iff fig1Root fig1Root_isPrimitiveRootQuadruple.1
      fig1Root_isPrimitiveRootQuadruple.2.1 hn_ne).2.mpr hadm
  have hloc2 : 0 < localFactor fig1Root (eVec 3) n 2 := by
    have hex8 : ∃ γ : Gamma, (8 : ℤ) ∣ (n - vGamma fig1Root γ 3) := hadm 8 (by decide)
    have h2 := (localFactor_two_eVec fig1Root fig1Root_isPrimitiveRootQuadruple.1
      fig1Root_isPrimitiveRootQuadruple.2.1 n).1 hex8
    rw [h2]; split_ifs <;> norm_num
  obtain ⟨hpart_lo, harch_lo, hmaj_lo⟩ := hmaj N hN1_le x y hx_box hy_box hcop n hband hadm
  have hpart_pos : 0 < partialSingularSeries fig1Root (wVec x y) (P.Q₀ (N : ℝ)) n := by linarith
  have harch_pos : 0 < archimedeanFactor fig1Root P (N : ℝ) x y n :=
    lt_of_lt_of_le (by positivity) harch_lo
  have hmaj_ne : majorTermXY fig1Root P (N : ℝ) x y n ≠ 0 := by
    intro h0
    have hre0 : (majorTermXY fig1Root P (N : ℝ) x y n).re = 0 := by rw [h0]; simp
    have hpos : 0 < (c_lo / 4) * singularSeries fig1Root n *
        (Sec3.paramT (N : ℝ) ^ Sec3.delta / (N : ℝ)) := by positivity
    linarith
  exact ⟨N, x, y, n, hL_lt, hband, hadm, Sec5a.family_nonempty_large P N hT1_ge hT2_ge,
    hcop, hΥx, hΥy, hloc2, hS_pos, hpart_pos, harch_pos, hmaj_ne⟩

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
