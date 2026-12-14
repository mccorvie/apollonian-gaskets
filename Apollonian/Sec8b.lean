module

public import Apollonian.Sec8a
import Apollonian.Sec8_Imports

/-!
# Section 8 (Part b): Opened-Square Decomposition and Lemma 8.1 (`Apollonian.Sec8b`)

Bourgain–Kontorovich (with Appendix by Varjú), *On the local-global conjecture for integral
Apollonian gaskets*, §8 (Minor arcs II: case $Q_0 \le Q < X$), pp. 43–45, eqs. (8.1)–(8.4):

1. Cauchy–Schwarz in $u$ (`cauchy_schwarz_RNU_hat`, eq. (8.1), p. 43).
2. The opened-square pair sub-sum `IQPair` for an arbitrary shift relation `R : ℤ → ℤ → Prop`,
   its diagonal/off-diagonal specializations `IQDiag` and `IQOffDiag`, exact additivity
   `IQPair_split`, and the general norm-sum bound `eq_8_3` ($\mathcal{I}_Q \le
   \|\mathcal{I}_Q^{(=)}\| + \|\mathcal{I}_Q^{(\neq)}\|$, generalizing eq. (8.3), p. 44; the
   signed form scoped to `Sec3.Chosen P` and $Q_0 \le Q < X$ is `eq_8_3_re` in `Sec8c`).
3. Factored modular-times-Archimedean block identities (`eq_8_2_block_even`,
   `eq_8_2_block_odd_q0_odd`, `eq_8_2_block_odd_q0_even`, generalizing the displayed even-$u$
   case of eq. (8.2), p. 44, independently of `Sec3.CircleParams`) expressing each
   $(u, \mathfrak{f}, \mathfrak{f}', q)$ block in terms of `Sec5b.Ssum` (5.30) and `Jf` (7.5)
   for both even and odd $u$.
4. The gcd-weighted sum `gcdWeightSum` (with `gcdWeightSum_nonneg`, `gcdWeightSum_mono`,
   `gcdWeightSum_pos_of_mem`) and **Lemma 8.1** (`lemma_8_1`, generalizing eq. (8.4), pp. 44–45,
   to arbitrary `CircleParams`, $Q < X$, and pair predicates `R`, with constants independent of
   `Υ`; the §8-scoped form is `lemma_8_1_in_range` in `Sec8c`).
5. Concrete Fig. 1 non-vacuity witness `joint_witness_8b` (for `P.C = 4`; the full
   `Sec3.Chosen P` witness activating all §8 integrals is `active_8` in `Sec8c`).

Continued in `Apollonian.Sec8c` (cutoff $H$ (8.6), split (8.7), Propositions 8.2–8.4,
Theorem 8.5, and full joint non-vacuity witness).
-/

public section

namespace Apollonian.Sec8

/-! ### 1. Cauchy–Schwarz and opened-square decomposition (Eqs. 8.1–8.3) -/

/-- Paper: §8, eq. (8.1), p. 43.
Applying Cauchy–Schwarz in the $u$-variable ($1 \le u < U$, $|\mu(u)| \le 1$) to (7.1) gives
$$\left|\widehat{\mathcal{R}_N^U}(\theta)\right|^2 \le U \sum_{1 \le u < U}
\left|\sum_{\mathfrak{f} \in \mathfrak{F}} e(-a\theta)\widehat{\mathcal{R}}_{f, u}(\theta)
\right|^2.$$ -/
theorem cauchy_schwarz_RNU_hat (v : Fin 4 → ℤ) (Υ : Sec3.SmoothWeight)
    (P : Sec3.CircleParams) {N : ℝ} (hN : 0 < N) (θ : ℝ) :
    ‖Sec3.RNU_hat v Υ P N θ‖ ^ 2 ≤
      P.U N * ∑ u ∈ Finset.Ico 1 ⌈P.U N⌉₊,
        ‖∑ p ∈ Sec3.familyPairs v P N,
          eChar (-(θ * ((Sec5b.tag v p).shift : ℝ))) *
            Rfu_hat (Sec5b.tag v p).form Υ (Sec3.paramX N) u θ‖ ^ 2 := by
  sorry

open scoped Classical in
/-- Paper: §8, eqs. (8.1)–(8.3) and (8.7), pp. 43–45.
The opened-square minor-arc sub-sum $\mathcal{I}_Q^{(R)}$ at dyadic scale $Q$, restricted to
ordered pairs $(\mathfrak{f}, \mathfrak{f}') \in \mathfrak{F}_T \times \mathfrak{F}_T$ whose
shifts $(a, a')$ satisfy the binary relation `R a a'`:
$$\mathcal{I}_Q^{(R)} := U \sum_{1 \le u < U} \sum_{\mathfrak{f} \in \mathfrak{F}}
\sum_{\substack{\mathfrak{f}' \in \mathfrak{F} \\ R(a, a')}} \sum_{Q \le q < 2Q}
\sideset{}{'}\sum_{r \bmod q} \int_{|\beta| < 1/(qM)}
e_q(r(a' - a)) e(\beta(a' - a))
\widehat{\mathcal{R}}_{f, u}\!\left(\frac{r}{q} + \beta\right)
\overline{\widehat{\mathcal{R}}_{f', u}\!\left(\frac{r}{q} + \beta\right)}\,d\beta.$$
Handles both even and odd $u$ uniformly; for $R \equiv \top$ this equals the opened-square
bound (8.2) on $\mathcal{I}_Q$. -/
@[expose] noncomputable def IQPair (v : Fin 4 → ℤ) (Υ : Sec3.SmoothWeight)
    (P : Sec3.CircleParams) (N Q : ℝ) (R : ℤ → ℤ → Prop) : ℂ :=
  (P.U N : ℂ) *
    ∑ u ∈ Finset.Ico 1 ⌈P.U N⌉₊,
      ∑ p ∈ Sec3.familyPairs v P N,
        ∑ p' ∈ (Sec3.familyPairs v P N).filter
            (fun p' => R (Sec5b.tag v p).shift (Sec5b.tag v p').shift),
          ∑ q ∈ Finset.Ico ⌈Q⌉₊ ⌈2 * Q⌉₊,
            ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
              ∫ β in {β : ℝ | |β| < 1 / ((q : ℝ) * Sec3.paramM N)},
                eqChar q ((r : ℤ) * ((Sec5b.tag v p').shift - (Sec5b.tag v p).shift)) *
                eChar (β * (((Sec5b.tag v p').shift - (Sec5b.tag v p).shift : ℤ) : ℝ)) *
                Rfu_hat (Sec5b.tag v p).form Υ (Sec3.paramX N) u ((r : ℝ) / q + β) *
                starRingEnd ℂ
                  (Rfu_hat (Sec5b.tag v p').form Υ (Sec3.paramX N) u ((r : ℝ) / q + β))

/-- Paper: §8, eq. (8.3), p. 44. The diagonal contribution $\mathcal{I}_Q^{(=)}$ ($a' = a$). -/
@[expose] noncomputable def IQDiag (v : Fin 4 → ℤ) (Υ : Sec3.SmoothWeight)
    (P : Sec3.CircleParams) (N Q : ℝ) : ℂ :=
  IQPair v Υ P N Q (fun a a' => a' = a)

/-- Paper: §8, eq. (8.3), p. 44. The off-diagonal contribution $\mathcal{I}_Q^{(\neq)}$
($a' \neq a$). -/
@[expose] noncomputable def IQOffDiag (v : Fin 4 → ℤ) (Υ : Sec3.SmoothWeight)
    (P : Sec3.CircleParams) (N Q : ℝ) : ℂ :=
  IQPair v Υ P N Q (fun a a' => a' ≠ a)

/-- Paper: §8, eqs. (8.1)–(8.2), pp. 43–44 (general form, valid for any $v, P, Q$).
Inserting the Cauchy–Schwarz inequality (8.1) into $\mathcal{I}_Q$ (3.24) and opening the square
yields $\mathcal{I}_Q \le \operatorname{Re} \mathcal{I}_Q^{(\top)}$ (in fact
$\mathcal{I}_Q^{(\top)}$ is real and nonnegative). Generalizes the displayed even-$u$ /
$Q_0 \le Q < X$ setup on pp. 43–44; see `eq_8_3_re` in `Sec8c` for the scoped §8 form. -/
theorem IQ_le_IQPair_top (v : Fin 4 → ℤ) (Υ : Sec3.SmoothWeight)
    (P : Sec3.CircleParams) {N : ℝ} (hN : 0 < N) (Q : ℝ) :
    Sec3.IQ v Υ P N Q ≤ (IQPair v Υ P N Q (fun _ _ => True)).re := by
  sorry

/-- Exact additivity of `IQPair` under disjoint decomposition of the shift predicate `R`. -/
theorem IQPair_split (v : Fin 4 → ℤ) (Υ : Sec3.SmoothWeight) (P : Sec3.CircleParams)
    (N Q : ℝ) (R R₁ R₂ : ℤ → ℤ → Prop)
    (hdisj : ∀ a a', ¬ (R₁ a a' ∧ R₂ a a'))
    (hunion : ∀ a a', R a a' ↔ R₁ a a' ∨ R₂ a a') :
    IQPair v Υ P N Q R = IQPair v Υ P N Q R₁ + IQPair v Υ P N Q R₂ := by
  classical
  unfold IQPair
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  set S := Sec3.familyPairs v P N
  set S₁ := S.filter (fun p' => R₁ (Sec5b.tag v p).shift (Sec5b.tag v p').shift)
  set S₂ := S.filter (fun p' => R₂ (Sec5b.tag v p).shift (Sec5b.tag v p').shift)
  have hdj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro p' hp1 hp2
    rw [Finset.mem_filter] at hp1 hp2
    exact hdisj _ _ ⟨hp1.2, hp2.2⟩
  have heq : S.filter (fun p' => R (Sec5b.tag v p).shift (Sec5b.tag v p').shift) = S₁ ∪ S₂ := by
    ext p'
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hp', hR⟩
      rcases (hunion _ _).mp hR with h1 | h2
      · exact Or.inl ⟨hp', h1⟩
      · exact Or.inr ⟨hp', h2⟩
    · rintro (⟨hp', h1⟩ | ⟨hp', h2⟩)
      · exact ⟨hp', (hunion _ _).mpr (Or.inl h1)⟩
      · exact ⟨hp', (hunion _ _).mpr (Or.inr h2)⟩
  rw [heq, Finset.sum_union hdj]

/-- Paper: §8, eq. (8.3), p. 44 (general norm-sum helper, valid for any $v, P, Q$).
Diagonal/off-diagonal decomposition $\mathcal{I}_Q \le \|\mathcal{I}_Q^{(=)}\| +
\|\mathcal{I}_Q^{(\neq)}\|$, deduced directly from `IQ_le_IQPair_top` and `IQPair_split`.
See `eq_8_3_re` in `Sec8c` for the signed real-part form scoped to `Sec3.Chosen P` and
$Q_0 \le Q < X$. -/
theorem eq_8_3 (v : Fin 4 → ℤ) (Υ : Sec3.SmoothWeight) (P : Sec3.CircleParams)
    {N : ℝ} (hN : 0 < N) (Q : ℝ) :
    Sec3.IQ v Υ P N Q ≤ ‖IQDiag v Υ P N Q‖ + ‖IQOffDiag v Υ P N Q‖ := by
  have hsplit : IQPair v Υ P N Q (fun _ _ => True) =
      IQDiag v Υ P N Q + IQOffDiag v Υ P N Q := by
    apply IQPair_split
    · intro a a' ⟨h1, h2⟩; exact h2 h1
    · intro a a'; simp [em]
  calc Sec3.IQ v Υ P N Q
      ≤ (IQPair v Υ P N Q (fun _ _ => True)).re := IQ_le_IQPair_top v Υ P hN Q
    _ ≤ ‖IQPair v Υ P N Q (fun _ _ => True)‖ := Complex.re_le_norm _
    _ = ‖IQDiag v Υ P N Q + IQOffDiag v Υ P N Q‖ := by rw [hsplit]
    _ ≤ ‖IQDiag v Υ P N Q‖ + ‖IQOffDiag v Υ P N Q‖ := norm_add_le _ _

/-! ### 2. Factored modular-times-Archimedean blocks (Eq. 8.2, p. 44) -/

/-- Paper: §8, eq. (8.2), p. 44 (factored modular-times-Archimedean block for even $u$;
general identity holding independently of spectral parameters).
For even $u \ge 1$ and $q \ge 1$, substituting (7.4) splits the $(u, \mathfrak{f}, \mathfrak{f}', q)$
block of `IQPair` into the modular pair sum `Sec5b.Ssum` (5.30) times the Archimedean $\beta$-integral
of `Jf`. -/
theorem eq_8_2_block_even (v : Fin 4 → ℤ) (Υ : Sec3.SmoothWeight)
    {N : ℝ} (hN : 0 < N) {u q : ℕ} (hu : 1 ≤ u) (heven : Even u) (hq : 1 ≤ q)
    (p p' : Gamma × Gamma) :
    let frakF := Sec5b.tag v p
    let frakF' := Sec5b.tag v p'
    let q₀ := q0Val q u
    let u₀ := u0Val q u
    HasSum (fun t : (ℤ × ℤ) × (ℤ × ℤ) =>
      (1 / ((u : ℂ) ^ 4)) *
        Sec5b.Ssum q q₀ frakF frakF' t.1.1 t.1.2 t.2.1 t.2.2 (u₀ : ℤ) *
        ∫ β in {β : ℝ | |β| < 1 / ((q : ℝ) * Sec3.paramM N)},
          Jf frakF.form Υ (Sec3.paramX N) β
            ((t.1.1 : ℝ) / ((u : ℝ) * (q₀ : ℝ))) ((t.1.2 : ℝ) / ((u : ℝ) * (q₀ : ℝ))) *
          starRingEnd ℂ (Jf frakF'.form Υ (Sec3.paramX N) β
            ((t.2.1 : ℝ) / ((u : ℝ) * (q₀ : ℝ))) ((t.2.2 : ℝ) / ((u : ℝ) * (q₀ : ℝ)))) *
          eChar (β * ((frakF'.shift - frakF.shift : ℤ) : ℝ)))
      (∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
        ∫ β in {β : ℝ | |β| < 1 / ((q : ℝ) * Sec3.paramM N)},
          eqChar q ((r : ℤ) * (frakF'.shift - frakF.shift)) *
          eChar (β * ((frakF'.shift - frakF.shift : ℤ) : ℝ)) *
          Rfu_hat frakF.form Υ (Sec3.paramX N) u ((r : ℝ) / q + β) *
          starRingEnd ℂ (Rfu_hat frakF'.form Υ (Sec3.paramX N) u ((r : ℝ) / q + β))) := by
  sorry

/-- Paper: §8, eq. (8.2), p. 44 (generalization of the displayed even-$u$ block to odd $u$ and
odd $q_0$, holding independently of spectral parameters).
Via `Rfu_hat_poisson_odd` and `Sf2_odd`, the modular factor equals `Sec5b.Ssum` at unit
$4 u_0$ (coprime to odd $q_0$), feeding directly into `Sec5b.lemma5_7`. -/
theorem eq_8_2_block_odd_q0_odd (v : Fin 4 → ℤ) (Υ : Sec3.SmoothWeight)
    {N : ℝ} (hN : 0 < N) {u q : ℕ} (hu : 1 ≤ u) (hodd : Odd u) (hq : 1 ≤ q)
    (hq₀_odd : Odd (q0Val q u)) (p p' : Gamma × Gamma) :
    let frakF := Sec5b.tag v p
    let frakF' := Sec5b.tag v p'
    let q₀ := q0Val q u
    let u₀ := u0Val q u
    HasSum (fun t : (ℤ × ℤ) × (ℤ × ℤ) =>
      (1 / (4 * (u : ℂ) ^ 4)) *
        Sec5b.Ssum q q₀ frakF frakF' t.1.1 (2 * t.1.2) t.2.1 (2 * t.2.2) (4 * (u₀ : ℤ)) *
        ∫ β in {β : ℝ | |β| < 1 / ((q : ℝ) * Sec3.paramM N)},
          Jf frakF.form Υ (Sec3.paramX N) β
            ((t.1.1 : ℝ) / (2 * (u : ℝ) * (q₀ : ℝ))) ((t.1.2 : ℝ) / ((u : ℝ) * (q₀ : ℝ))) *
          starRingEnd ℂ (Jf frakF'.form Υ (Sec3.paramX N) β
            ((t.2.1 : ℝ) / (2 * (u : ℝ) * (q₀ : ℝ))) ((t.2.2 : ℝ) / ((u : ℝ) * (q₀ : ℝ)))) *
          eChar (β * ((frakF'.shift - frakF.shift : ℤ) : ℝ)))
      (∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
        ∫ β in {β : ℝ | |β| < 1 / ((q : ℝ) * Sec3.paramM N)},
          eqChar q ((r : ℤ) * (frakF'.shift - frakF.shift)) *
          eChar (β * ((frakF'.shift - frakF.shift : ℤ) : ℝ)) *
          Rfu_hat frakF.form Υ (Sec3.paramX N) u ((r : ℝ) / q + β) *
          starRingEnd ℂ (Rfu_hat frakF'.form Υ (Sec3.paramX N) u ((r : ℝ) / q + β))) := by
  sorry

/-- Paper: §8, eq. (8.2), p. 44 (generalization of the displayed even-$u$ block to odd $u$ and
even $q_0$, holding independently of spectral parameters).
Via `Rfu_hat_poisson_odd`, `Sf2_even_odd_n`, and `Sf2_even_even_n`, only even $n = 2 n_0,
n' = 2 n'_0$ survive and the modular factor splits into four `Sec5b.Ssum` terms, feeding directly
into `Sec5b.lemma5_7`. -/
theorem eq_8_2_block_odd_q0_even (v : Fin 4 → ℤ) (Υ : Sec3.SmoothWeight)
    {N : ℝ} (hN : 0 < N) {u q : ℕ} (hu : 1 ≤ u) (hodd : Odd u) (hq : 1 ≤ q)
    (hq₀_even : Even (q0Val q u)) (p p' : Gamma × Gamma) :
    let frakF := Sec5b.tag v p
    let frakF' := Sec5b.tag v p'
    let q₀ := q0Val q u
    let u₀ := u0Val q u
    let h := ((q₀ / 2 : ℕ) : ℤ)
    HasSum (fun t : (ℤ × ℤ) × (ℤ × ℤ) =>
      (1 / (4 * (u : ℂ) ^ 4)) *
        (Sec5b.Ssum q q₀ frakF frakF' t.1.1 t.1.2 t.2.1 t.2.2 (u₀ : ℤ) +
         Sec5b.Ssum q q₀ frakF frakF' (t.1.1 + h) t.1.2 t.2.1 t.2.2 (u₀ : ℤ) +
         Sec5b.Ssum q q₀ frakF frakF' t.1.1 t.1.2 (t.2.1 + h) t.2.2 (u₀ : ℤ) +
         Sec5b.Ssum q q₀ frakF frakF' (t.1.1 + h) t.1.2 (t.2.1 + h) t.2.2 (u₀ : ℤ)) *
        ∫ β in {β : ℝ | |β| < 1 / ((q : ℝ) * Sec3.paramM N)},
          Jf frakF.form Υ (Sec3.paramX N) β
            ((t.1.1 : ℝ) / ((u : ℝ) * (q₀ : ℝ))) ((t.1.2 : ℝ) / ((u : ℝ) * (q₀ : ℝ))) *
          starRingEnd ℂ (Jf frakF'.form Υ (Sec3.paramX N) β
            ((t.2.1 : ℝ) / ((u : ℝ) * (q₀ : ℝ))) ((t.2.2 : ℝ) / ((u : ℝ) * (q₀ : ℝ)))) *
          eChar (β * ((frakF'.shift - frakF.shift : ℤ) : ℝ)))
      (∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
        ∫ β in {β : ℝ | |β| < 1 / ((q : ℝ) * Sec3.paramM N)},
          eqChar q ((r : ℤ) * (frakF'.shift - frakF.shift)) *
          eChar (β * ((frakF'.shift - frakF.shift : ℤ) : ℝ)) *
          Rfu_hat frakF.form Υ (Sec3.paramX N) u ((r : ℝ) / q + β) *
          starRingEnd ℂ (Rfu_hat frakF'.form Υ (Sec3.paramX N) u ((r : ℝ) / q + β))) := by
  sorry

/-! ### 3. The gcd-weighted sum and Lemma 8.1 (Eq. 8.4, pp. 44–45) -/

open scoped Classical in
/-- Paper: §8, Lemma 8.1, eq. (8.4), p. 44.
The gcd-weighted arithmetic sum appearing on the right-hand side of Lemma 8.1 for a general
shift relation `R : ℤ → ℤ → Prop`:
$$\sum_{\mathfrak{f} \in \mathfrak{F}} \sum_{\substack{\mathfrak{f}' \in \mathfrak{F} \\ R(a, a')}}
\sum_{Q \le q < 2Q} \frac{\{(a^2, q) \cdot ((a')^2, q)\}^{1/2} (a - a', q)^{1/4}}{q^{5/4}}.$$ -/
@[expose] noncomputable def gcdWeightSum (v : Fin 4 → ℤ) (P : Sec3.CircleParams)
    (N Q : ℝ) (R : ℤ → ℤ → Prop) : ℝ :=
  ∑ p ∈ Sec3.familyPairs v P N,
    ∑ p' ∈ (Sec3.familyPairs v P N).filter
        (fun p' => R (Sec5b.tag v p).shift (Sec5b.tag v p').shift),
      ∑ q ∈ Finset.Ico ⌈Q⌉₊ ⌈2 * Q⌉₊,
        let a := (Sec5b.tag v p).shift
        let a' := (Sec5b.tag v p').shift
        ((((Int.gcd (a ^ 2) (q : ℤ) : ℕ) : ℝ) *
          ((Int.gcd (a' ^ 2) (q : ℤ) : ℕ) : ℝ)) ^ (1 / 2 : ℝ) *
          ((Int.gcd (a - a') (q : ℤ) : ℕ) : ℝ) ^ (1 / 4 : ℝ)) /
          ((q : ℝ) ^ (5 / 4 : ℝ))

/-- Nonnegativity of `gcdWeightSum`. -/
theorem gcdWeightSum_nonneg (v : Fin 4 → ℤ) (P : Sec3.CircleParams) (N Q : ℝ)
    (R : ℤ → ℤ → Prop) :
    0 ≤ gcdWeightSum v P N Q R := by
  classical
  unfold gcdWeightSum
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    by positivity

/-- Monotonicity of `gcdWeightSum` in the shift predicate `R`. -/
theorem gcdWeightSum_mono (v : Fin 4 → ℤ) (P : Sec3.CircleParams) (N Q : ℝ)
    {R₁ R₂ : ℤ → ℤ → Prop} (h : ∀ a a', R₁ a a' → R₂ a a') :
    gcdWeightSum v P N Q R₁ ≤ gcdWeightSum v P N Q R₂ := by
  classical
  unfold gcdWeightSum
  refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro p' hp'
    rw [Finset.mem_filter] at hp' ⊢
    exact ⟨hp'.1, h _ _ hp'.2⟩
  · intro _ _ _
    exact Finset.sum_nonneg fun _ _ => by positivity

/-- Positivity criterion for `gcdWeightSum`: a single active triple `(p, p', q)` with `1 ≤ q`
and `R (shift p) (shift p')` forces `0 < gcdWeightSum v P N Q R`. -/
theorem gcdWeightSum_pos_of_mem {v : Fin 4 → ℤ} {P : Sec3.CircleParams} {N Q : ℝ}
    {R : ℤ → ℤ → Prop} {p p' : Gamma × Gamma} {q : ℕ}
    (hp : p ∈ Sec3.familyPairs v P N) (hp' : p' ∈ Sec3.familyPairs v P N)
    (hR : R (Sec5b.tag v p).shift (Sec5b.tag v p').shift)
    (hq : q ∈ Finset.Ico ⌈Q⌉₊ ⌈2 * Q⌉₊) (hq1 : 1 ≤ q) :
    0 < gcdWeightSum v P N Q R := by
  classical
  let term : (Gamma × Gamma) → (Gamma × Gamma) → ℕ → ℝ := fun r r' k =>
    let a := (Sec5b.tag v r).shift
    let a' := (Sec5b.tag v r').shift
    ((((Int.gcd (a ^ 2) (k : ℤ) : ℕ) : ℝ) *
      ((Int.gcd (a' ^ 2) (k : ℤ) : ℕ) : ℝ)) ^ (1 / 2 : ℝ) *
      ((Int.gcd (a - a') (k : ℤ) : ℕ) : ℝ) ^ (1 / 4 : ℝ)) /
      ((k : ℝ) ^ (5 / 4 : ℝ))
  have hnn : ∀ r r' k, 0 ≤ term r r' k := fun r r' k =>
    div_nonneg
      (mul_nonneg (Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      (Real.rpow_nonneg (Nat.cast_nonneg k) _)
  have hq_ne : (q : ℤ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hq1
  have hpos : 0 < term p p' q := by
    have hg1 : 0 < ((Int.gcd ((Sec5b.tag v p).shift ^ 2) (q : ℤ) : ℕ) : ℝ) := by
      exact_mod_cast Int.gcd_pos_of_ne_zero_right _ hq_ne
    have hg2 : 0 < ((Int.gcd ((Sec5b.tag v p').shift ^ 2) (q : ℤ) : ℕ) : ℝ) := by
      exact_mod_cast Int.gcd_pos_of_ne_zero_right _ hq_ne
    have hg3 : 0 < ((Int.gcd ((Sec5b.tag v p).shift - (Sec5b.tag v p').shift) (q : ℤ) : ℕ) : ℝ) := by
      exact_mod_cast Int.gcd_pos_of_ne_zero_right _ hq_ne
    exact div_pos
      (mul_pos (Real.rpow_pos_of_pos (mul_pos hg1 hg2) _) (Real.rpow_pos_of_pos hg3 _))
      (Real.rpow_pos_of_pos hq_pos _)
  have h1 : term p p' q ≤ ∑ k ∈ Finset.Ico ⌈Q⌉₊ ⌈2 * Q⌉₊, term p p' k :=
    Finset.single_le_sum (fun k _ => hnn p p' k) hq
  have hp'_flt : p' ∈ (Sec3.familyPairs v P N).filter
      (fun r' => R (Sec5b.tag v p).shift (Sec5b.tag v r').shift) :=
    Finset.mem_filter.mpr ⟨hp', hR⟩
  have h2 : ∑ k ∈ Finset.Ico ⌈Q⌉₊ ⌈2 * Q⌉₊, term p p' k ≤
      ∑ r' ∈ (Sec3.familyPairs v P N).filter
          (fun r' => R (Sec5b.tag v p).shift (Sec5b.tag v r').shift),
        ∑ k ∈ Finset.Ico ⌈Q⌉₊ ⌈2 * Q⌉₊, term p r' k :=
    Finset.single_le_sum (fun r' _ => Finset.sum_nonneg fun k _ => hnn p r' k) hp'_flt
  have h3 : ∑ r' ∈ (Sec3.familyPairs v P N).filter
        (fun r' => R (Sec5b.tag v p).shift (Sec5b.tag v r').shift),
      ∑ k ∈ Finset.Ico ⌈Q⌉₊ ⌈2 * Q⌉₊, term p r' k ≤ gcdWeightSum v P N Q R := by
    change _ ≤ ∑ r ∈ Sec3.familyPairs v P N,
      ∑ r' ∈ (Sec3.familyPairs v P N).filter
          (fun r' => R (Sec5b.tag v r).shift (Sec5b.tag v r').shift),
        ∑ k ∈ Finset.Ico ⌈Q⌉₊ ⌈2 * Q⌉₊, term r r' k
    exact Finset.single_le_sum (f := fun r =>
      ∑ r' ∈ (Sec3.familyPairs v P N).filter
          (fun r' => R (Sec5b.tag v r).shift (Sec5b.tag v r').shift),
        ∑ k ∈ Finset.Ico ⌈Q⌉₊ ⌈2 * Q⌉₊, term r r' k)
      (fun r _ => Finset.sum_nonneg fun r' _ => Finset.sum_nonneg fun k _ => hnn r r' k) hp
  exact lt_of_lt_of_le hpos (h1.trans (h2.trans h3))

/-- Paper: §8, Lemma 8.1, eq. (8.4), pp. 44–45 (general form for arbitrary `CircleParams` and
$Q < X$; see `lemma_8_1_in_range` in `Sec8c` for the form scoped to `Sec3.Chosen P` and
$Q_0 \le Q < X$).
Assuming $Q < X$, for every shift predicate `R : ℤ → ℤ → Prop` (in particular `=`, `≠`,
`(≠, > H)`, and `(≠, ≤ H)`),
$$\|\mathcal{I}_Q^{(R)}\| \le C U^6 \frac{X^2}{T}
\sum_{\mathfrak{f} \in \mathfrak{F}} \sum_{\substack{\mathfrak{f}' \in \mathfrak{F} \\ R(a, a')}}
\sum_{Q \le q < 2Q} \frac{\{(a^2, q) \cdot ((a')^2, q)\}^{1/2} (a - a', q)^{1/4}}{q^{5/4}}.$$
Handles both even and odd $u$ uniformly via `eq_8_2_block_even`, `eq_8_2_block_odd_q0_odd`,
and `eq_8_2_block_odd_q0_even`, with constant `C` independent of `Υ`, `N`, `Q`, and `R`.
Deviation: E-207, E-801. Stated for each swapped quadruple `swapCoord j v₀` (`j : Fin 4`,
using `Sec3.swapped_valid` to feed `Sec5b.lemma5_7`; `E-207`). In the printed proof on pp. 44–45,
the appeal to (7.7) with a fixed frequency cutoff requires summing the nonstationary tail by
repeated integration by parts when $q \asymp X$; with $d = (u^2, q)$, the effective count per
coordinate is $O(1 + u / d)$ and $d^2 u^{-4} (1 + u / d)^4$ is bounded (`E-801`). -/
theorem lemma_8_1 (v₀ : Fin 4 → ℤ) (hv₀ : IsPrimitiveRootQuadruple v₀) (j : Fin 4)
    (P : Sec3.CircleParams) :
    ∃ C : ℝ, 0 < C ∧ ∀ Υ : Sec3.SmoothWeight, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ Q : ℝ, Q < Sec3.paramX N →
        ∀ R : ℤ → ℤ → Prop,
          ‖IQPair (Sec3.swapCoord j v₀) Υ P N Q R‖ ≤
            C * P.U N ^ 6 * (Sec3.paramX N ^ 2 / Sec3.paramT N) *
              gcdWeightSum (Sec3.swapCoord j v₀) P N Q R := by
  sorry

/-! ### 4. Concrete joint non-vacuity witness on Fig. 1 -/

/-- Non-vacuity witness for `Apollonian.Sec8b`: on Fig. 1 (`fig1Root`, slot `j = 3`) with
a `CircleParams` having `P.C = 4` (not `Sec3.Chosen`, which forces $P.C > 10^{30}/2$), at scale
$N = 6^{125}$ and $Q = Q_0(N)$, we simultaneously have $1 < Q_0(N) < X(N)$, $1 < U(N)$,
$(1, S_1 S_2) \in \mathfrak{F}_T$, $2 \in [Q, 2Q)$, and strictly positive diagonal
`gcdWeightSum`. For the full joint witness with `Sec3.Chosen P` activating all §8 integrals and
off-diagonal sums, see `active_8` in `Apollonian.Sec8c`. -/
theorem joint_witness_8b :
    ∃ (P : Sec3.CircleParams) (N : ℕ) (Q : ℝ),
      let w := Sec3.swapCoord 3 fig1Root
      IsPrimitiveRootQuadruple fig1Root ∧ 1 ≤ N ∧
      1 < P.Q₀ N ∧ P.Q₀ N ≤ Q ∧ Q < Sec3.paramX N ∧ 1 < P.U N ∧
      ((1 : Gamma), Sec5b.fig1S1S2) ∈ Sec3.familyPairs w P N ∧
      2 ∈ Finset.Ico ⌈Q⌉₊ ⌈2 * Q⌉₊ ∧
      0 < gcdWeightSum w P N Q (fun a a' => a' = a) := by
  classical
  rcases Sec3.exists_C_eq_four with ⟨P, hC⟩
  let N : ℕ := 6 ^ 125
  let Q : ℝ := P.Q₀ N
  have hN_cast : (N : ℝ) = (6 : ℝ) ^ (125 : ℕ) := by norm_num [N]
  have hT_gt_one : 1 < Sec3.paramT N := by
    unfold Sec3.paramT
    rw [hN_cast]
    exact Real.one_lt_rpow (by norm_num) (by norm_num)
  have hT_le_16 : Sec3.paramT N < 16 := by
    unfold Sec3.paramT
    rw [hN_cast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have hpow : (6 : ℝ) ^ ((125 : ℝ) * (1 / 100)) < (6 : ℝ) ^ (3 / 2 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
    have h16 : (6 : ℝ) ^ (3 / 2 : ℝ) < 16 := by
      have hsq : ((6 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = 216 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 6) (3 / 2 : ℝ)]
    linarith
  have hd_sub_pos : 0 < (Sec3.delta - P.Θ₁) / 20 := by
    linarith [P.Θ₁_lt_delta]
  have hd_sub_lt : (Sec3.delta - P.Θ₁) / 20 < 1 / 20 := by
    linarith [Sec3.delta_lt_two, P.one_lt_Θ₁]
  have hQ_gt_one : 1 < Q := by
    change 1 < P.Q₀ N
    unfold Sec3.CircleParams.Q₀
    exact Real.one_lt_rpow hT_gt_one hd_sub_pos
  have hQ_lt_two : Q < 2 := by
    change P.Q₀ N < 2
    unfold Sec3.CircleParams.Q₀
    have h1 : Sec3.paramT N ^ ((Sec3.delta - P.Θ₁) / 20) < 16 ^ ((Sec3.delta - P.Θ₁) / 20) :=
      Real.rpow_lt_rpow (by linarith) hT_le_16 hd_sub_pos
    have h2 : (16 : ℝ) ^ ((Sec3.delta - P.Θ₁) / 20) < (16 : ℝ) ^ (1 / 20 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hd_sub_lt
    have h3 : (16 : ℝ) ^ (1 / 20 : ℝ) < 2 := by
      have h4 : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
        rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num)]
        norm_num
      have h5 : (16 : ℝ) ^ (1 / 20 : ℝ) < (16 : ℝ) ^ (1 / 4 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
      linarith
    linarith
  have hX_gt_two : 2 < Sec3.paramX N := by
    unfold Sec3.paramX
    rw [hN_cast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have h1 : (6 : ℝ) ^ (1 : ℝ) < (6 : ℝ) ^ ((125 : ℝ) * (99 / 200)) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
    norm_num at h1
    linarith
  have hU_gt_one : 1 < P.U N := by
    unfold Sec3.CircleParams.U
    exact Real.one_lt_rpow hQ_gt_one (by positivity [P.η₀_pos])
  have hmem_p : ((1 : Gamma), Sec5b.fig1S1S2) ∈
      Sec3.familyPairs (Sec3.swapCoord 3 fig1Root) P N := by
    rw [Sec3.swapCoord_three, hN_cast]
    exact Sec3.one_fig1S1S2_mem_familyPairs P hC
  have hmem_q : 2 ∈ Finset.Ico ⌈Q⌉₊ ⌈2 * Q⌉₊ := by
    rw [Finset.mem_Ico]
    constructor
    · exact Nat.ceil_le.mpr (le_of_lt hQ_lt_two)
    · exact Nat.lt_ceil.mpr (by norm_num; linarith)
  have hsum_pos : 0 < gcdWeightSum (Sec3.swapCoord 3 fig1Root) P N Q (fun a a' => a' = a) :=
    gcdWeightSum_pos_of_mem hmem_p hmem_p rfl hmem_q (by decide)
  exact ⟨P, N, Q, fig1Root_isPrimitiveRootQuadruple, Nat.one_le_pow _ _ (by decide),
    hQ_gt_one, le_refl Q, lt_trans hQ_lt_two hX_gt_two, hU_gt_one, hmem_p, hmem_q, hsum_pos⟩

end Apollonian.Sec8
