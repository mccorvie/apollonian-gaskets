module

public import Apollonian.Sec3a
public import Apollonian.Sec3b
public import Apollonian.Sec5b1
public import Apollonian.Sec5b2
import Apollonian.Sec9_Imports

/-!
# Section 9 (Part a): Minor Arcs III — Completion and Decomposition (`Apollonian.Sec9a`)

Bourgain–Kontorovich (with Appendix by Varjú), *On the local-global conjecture for integral
Apollonian gaskets*, §9, pp. 47–50 (eqs. (9.1)–(9.5) and (9.9)):

1. Reduced-fraction parameters $\tilde{q} = (u^2, q)$, $q_0 = q/\tilde{q}$, $u_0 = u^2/\tilde{q}$
   (eq. (7.3), p. 40) and the symmetric residue system `symRes q₀` (`|n| ≤ q₀/2`, Deviation: E-901).
2. Sub-sums $\widehat{\mathcal{R}}_{f, u}$ (eqs. (7.1)–(7.2), p. 40) and Archimedean exponential
   sums $\lambda_f$ (eq. (9.1), p. 48), $\lambda_f^{\mathrm{odd}}$, and the unified
   `lambdaEff` handling both even and odd $u$ (Deviation: E-901).
3. Effective modular exponential sums `SfEff` and `SsumEff` (built from `Apollonian.Sec5b.Sf`
   and `Apollonian.Sec5b.Ssum`), the completion identity (eq. (9.2), p. 48) for all $u \ge 1$,
   and the exact pair-sum reduction `SsumEff_eq_sum_SfEff`.
4. The Archimedean $\beta$-integral `archIntegral` (Deviation: E-903), the post-Cauchy–Schwarz
   pair sum `IQSum` / `IQPart` (eq. (9.4), p. 48; Deviation: E-904), and the minor-arc
   decompositions $\mathcal{I}_Q \le \mathcal{I}_Q^{(=)} + \mathcal{I}_Q^{(\neq)}$ (eq. (9.5),
   p. 48) and $\mathcal{I}_Q^{(=)} \le \mathcal{I}_Q^{(=,=)} + \mathcal{I}_Q^{(=,\neq)}$
   (eq. (9.9), p. 50; exact additivity holds for `IQSum` and for the nonnegative majorant
   `lemma9_1RHS` in `Apollonian.Sec9b`).

Lemma 9.1, Propositions 9.2–9.4, Theorem 9.5, and joint non-vacuity witnesses live in
`Apollonian.Sec9b`, re-exported with this module by `Apollonian.Sec9`.
-/

public section

namespace Apollonian.Sec9

/-! ### 1. Reduced-fraction parameters (eq. 7.3) and symmetric residues -/

/-- Paper: §7, eq. (7.3), p. 40; recalled in §9, p. 48.
The greatest common divisor $\tilde{q} := (u^2, q)$. -/
@[expose] def qTilde (q u : ℕ) : ℕ :=
  Nat.gcd (u ^ 2) q

/-- Paper: §7, eq. (7.3), p. 40; recalled in §9, p. 48.
The reduced denominator $q_0 := q / \tilde{q} = q / (u^2, q)$. -/
@[expose] def q0Val (q u : ℕ) : ℕ :=
  q / qTilde q u

/-- Paper: §7, eq. (7.3), p. 40; recalled in §9, p. 48.
The reduced numerator $u_0 := u^2 / \tilde{q} = u^2 / (u^2, q)$. -/
@[expose] def u0Val (q u : ℕ) : ℕ :=
  u ^ 2 / qTilde q u

/-- For $1 \le q$, the reduced denominator $q_0 = q / (u^2, q)$ satisfies $1 \le q_0$. -/
theorem q0Val_pos {q u : ℕ} (hq : 1 ≤ q) : 1 ≤ q0Val q u := by
  have hq0 : 0 < q := by omega
  have hle : qTilde q u ≤ q := Nat.gcd_le_right _ hq0
  have hdvd : qTilde q u ∣ q := Nat.gcd_dvd_right _ _
  have hpos : 0 < qTilde q u := Nat.gcd_pos_of_pos_right _ hq0
  exact Nat.div_pos hle hpos

/-- For $1 \le q$, the reduced denominator $q_0 = q / (u^2, q)$ divides $q$. -/
theorem q0Val_dvd (q u : ℕ) (_hq : 1 ≤ q) : q0Val q u ∣ q :=
  Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)

/-- Paper: §7, eq. (7.3), p. 40. The reduced numerator $u_0$ and denominator $q_0$ are coprime
whenever $1 \le q$. -/
theorem coprime_u0Val_q0Val {q u : ℕ} (hq : 1 ≤ q) :
    Nat.Coprime (u0Val q u) (q0Val q u) :=
  Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right _ (by omega))

/-- Paper: §7, eq. (7.3), p. 40. Since $q / q_0 = \tilde{q} = (u^2, q) \le u^2$, we have
$q / q_0 \le u^2$ for all $1 \le q$ and $1 \le u$. -/
theorem q_div_q0Val_le {q u : ℕ} (hq : 1 ≤ q) (hu : 1 ≤ u) :
    (q : ℝ) / (q0Val q u : ℝ) ≤ (u : ℝ) ^ 2 := by
  have hq0_pos : (0 : ℝ) < (q0Val q u : ℝ) := by exact_mod_cast q0Val_pos hq
  rw [div_le_iff₀ hq0_pos]
  have hmul : qTilde q u * q0Val q u = q :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_right (u ^ 2) q)
  have hle : qTilde q u ≤ u ^ 2 := Nat.gcd_le_left _ (by positivity)
  have hnat : q ≤ u ^ 2 * q0Val q u :=
    calc q = qTilde q u * q0Val q u := hmul.symm
    _ ≤ u ^ 2 * q0Val q u := Nat.mul_le_mul_right _ hle
  exact_mod_cast hnat

/-- Paper: §9, eqs. (9.2)–(9.6), pp. 48–49.
Deviation: E-901. Symmetric complete residue system modulo $q_0$:
$\{-\lfloor q_0/2 \rfloor, \dots, q_0 - \lfloor q_0/2 \rfloor - 1\}$, of cardinality $q_0$,
so every representative satisfies $|n| \le q_0 / 2$ (replacing the printed range $0 \le n < q_0$
in (9.3)–(9.4) so non-oscillatory residues near $q_0$ are not dropped upon truncation). -/
@[expose] def symRes (q₀ : ℕ) : Finset ℤ :=
  Finset.Ico (-((q₀ / 2 : ℕ) : ℤ)) ((q₀ : ℤ) - ((q₀ / 2 : ℕ) : ℤ))

/-- Cardinality of the symmetric residue system `symRes q₀` equals `q₀`. -/
theorem card_symRes (q₀ : ℕ) : (symRes q₀).card = q₀ := by
  unfold symRes
  rw [Int.card_Ico]
  omega

/-- Every representative in `symRes q₀` has absolute value at most $q_0 / 2$. -/
theorem abs_le_half_of_mem_symRes {q₀ : ℕ} {n : ℤ} (hn : n ∈ symRes q₀) :
    |(n : ℝ)| ≤ (q₀ : ℝ) / 2 := by
  unfold symRes at hn
  rw [Finset.mem_Ico] at hn
  have h1 : -(q₀ : ℤ) ≤ 2 * n := by omega
  have h2 : 2 * n ≤ (q₀ : ℤ) := by omega
  have h1r : -(q₀ : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast h1
  have h2r : 2 * (n : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast h2
  rw [abs_le]
  constructor <;> linarith

/-! ### 2. Sub-sums $\widehat{\mathcal{R}}_{f, u}$ and Archimedean sums $\lambda_f$ (eqs. 7.1–7.2, 9.1) -/

/-- Paper: §7, eqs. (7.1)–(7.2), p. 40; used in §9, eqs. (9.1)–(9.3), p. 48.
The quadratic exponential sub-sum
$$\widehat{\mathcal{R}}_{f, u}(\theta) :=
\sum_{\substack{x, y \in \mathbb{Z} \\ u \mid 2x,\ u \mid y}}
\Upsilon\Big(\frac{2x}{X}\Big)\Upsilon\Big(\frac{y}{X}\Big) e(\theta f(2x, y)),$$
defined uniformly for both even and odd $u \ge 1$. -/
@[expose] noncomputable def Rfu_hat (f : Sec5b.BinaryQuadForm) (Υ : Sec3.SmoothWeight)
    (X : ℝ) (u : ℕ) (θ : ℝ) : ℂ :=
  ∑ᶠ xy : ℤ × ℤ,
    if (u : ℤ) ∣ (2 * xy.1) ∧ (u : ℤ) ∣ xy.2 then
      ((Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) : ℝ) : ℂ) *
        eChar (θ * (f.eval (2 * xy.1) xy.2 : ℝ))
    else 0

/-- Paper: §7, eq. (7.1), p. 40; recalled in §9, p. 48.
Reversing the order of summation in $\widehat{\mathcal{R}^U_N}(\theta)$ (eq. (3.9)):
$$\widehat{\mathcal{R}^U_N}(\theta) =
\sum_{1 \le u < U} \mu(u) \sum_{\mathfrak{f} \in \mathfrak{F}} e(-a\theta)
\widehat{\mathcal{R}}_{f, u}(\theta).$$ -/
theorem RNU_hat_eq_sum_Rfu_hat (v : Fin 4 → ℤ) (Υ : Sec3.SmoothWeight) (P : Sec3.CircleParams)
    {N : ℝ} (hN : 0 < N) (θ : ℝ) :
    Sec3.RNU_hat v Υ P N θ =
      ∑ u ∈ Finset.Ico 1 ⌈P.U N⌉₊,
        (ArithmeticFunction.moebius u : ℂ) *
          ∑ p ∈ Sec3.familyPairs v P N,
            eChar (-(((Sec5b.tag v p).shift : ℝ) * θ)) *
              Rfu_hat (Sec5b.tag v p).form Υ (Sec3.paramX N) u θ := by
  unfold Sec3.RNU_hat
  set X : ℝ := Sec3.paramX N
  have hX : 0 < X := Real.rpow_pos_of_pos hN _
  set B : Finset (ℤ × ℤ) := Finset.Icc (0 : ℤ) ⌈X⌉ ×ˢ Finset.Icc (0 : ℤ) ⌈2 * X⌉
  have hmemB : ∀ xy : ℤ × ℤ,
      Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) ≠ 0 → xy ∈ B ∧ xy.2 ≠ 0 := by
    intro xy hne
    have h1 : Υ (2 * (xy.1 : ℝ) / X) ≠ 0 := left_ne_zero_of_mul hne
    have h2 : Υ ((xy.2 : ℝ) / X) ≠ 0 := right_ne_zero_of_mul hne
    have hI1 : 2 * (xy.1 : ℝ) / X ∈ Set.Icc (1 : ℝ) 2 :=
      Υ.tsupport_subset (subset_tsupport _ h1)
    have hI2 : (xy.2 : ℝ) / X ∈ Set.Icc (1 : ℝ) 2 :=
      Υ.tsupport_subset (subset_tsupport _ h2)
    rw [Set.mem_Icc, le_div_iff₀ hX, div_le_iff₀ hX] at hI1 hI2
    have hx0 : (0 : ℤ) ≤ xy.1 := by
      have : (0 : ℝ) ≤ (xy.1 : ℝ) := by linarith
      exact_mod_cast this
    have hx1 : xy.1 ≤ ⌈X⌉ := by
      have : (xy.1 : ℝ) ≤ (⌈X⌉ : ℝ) := by linarith [Int.le_ceil X]
      exact_mod_cast this
    have hy0 : (0 : ℤ) < xy.2 := by
      have : (0 : ℝ) < (xy.2 : ℝ) := by linarith
      exact_mod_cast this
    have hy1 : xy.2 ≤ ⌈2 * X⌉ := by
      have : (xy.2 : ℝ) ≤ (⌈2 * X⌉ : ℝ) := by linarith [Int.le_ceil (2 * X)]
      exact_mod_cast this
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hx0, hx1⟩,
      Finset.mem_Icc.mpr ⟨le_of_lt hy0, hy1⟩⟩, ne_of_gt hy0⟩
  have hLHS_finsum : ∀ p : Gamma × Gamma,
      (∑ᶠ xy : ℤ × ℤ,
        ((Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) *
            ∑ u ∈ (Int.gcd (2 * xy.1) xy.2).divisors with ((u : ℕ) : ℝ) < P.U N,
              (ArithmeticFunction.moebius u : ℝ) : ℝ) : ℂ) *
          eChar (θ * ((Sec5b.tag v p).eval (2 * xy.1) xy.2 : ℝ))) =
      ∑ xy ∈ B,
        ((Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) *
            ∑ u ∈ (Int.gcd (2 * xy.1) xy.2).divisors with ((u : ℕ) : ℝ) < P.U N,
              (ArithmeticFunction.moebius u : ℝ) : ℝ) : ℂ) *
          eChar (θ * ((Sec5b.tag v p).eval (2 * xy.1) xy.2 : ℝ)) := by
    intro p
    refine finsum_eq_sum_of_support_subset _ fun xy hxy => ?_
    rw [Function.mem_support] at hxy
    have hne : Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) ≠ 0 := by
      intro h0
      apply hxy
      simp [h0]
    exact (hmemB xy hne).1
  have hRHS_finsum : ∀ (p : Gamma × Gamma) (u : ℕ),
      Rfu_hat (Sec5b.tag v p).form Υ X u θ =
      ∑ xy ∈ B,
        if (u : ℤ) ∣ (2 * xy.1) ∧ (u : ℤ) ∣ xy.2 then
          ((Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) : ℝ) : ℂ) *
            eChar (θ * ((Sec5b.tag v p).form.eval (2 * xy.1) xy.2 : ℝ))
        else 0 := by
    intro p u
    unfold Rfu_hat
    refine finsum_eq_sum_of_support_subset _ fun xy hxy => ?_
    rw [Function.mem_support] at hxy
    have hne : Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) ≠ 0 := by
      intro h0
      apply hxy
      simp [h0]
    exact (hmemB xy hne).1
  have heChar_split : ∀ (p : Gamma × Gamma) (xy : ℤ × ℤ),
      eChar (θ * ((Sec5b.tag v p).eval (2 * xy.1) xy.2 : ℝ)) =
        eChar (-(((Sec5b.tag v p).shift : ℝ) * θ)) *
          eChar (θ * ((Sec5b.tag v p).form.eval (2 * xy.1) xy.2 : ℝ)) := by
    intro p xy
    unfold eChar Sec5b.ShiftedQuadForm.eval
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [hLHS_finsum, hRHS_finsum]
  have hterm : ∀ (p : Gamma × Gamma) (xy : ℤ × ℤ),
      ((Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) *
          ∑ u ∈ (Int.gcd (2 * xy.1) xy.2).divisors with ((u : ℕ) : ℝ) < P.U N,
            (ArithmeticFunction.moebius u : ℝ) : ℝ) : ℂ) *
        eChar (θ * ((Sec5b.tag v p).eval (2 * xy.1) xy.2 : ℝ)) =
      ∑ u ∈ Finset.Ico 1 ⌈P.U N⌉₊,
        (ArithmeticFunction.moebius u : ℂ) *
          (eChar (-(((Sec5b.tag v p).shift : ℝ) * θ)) *
            if (u : ℤ) ∣ (2 * xy.1) ∧ (u : ℤ) ∣ xy.2 then
              ((Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) : ℝ) : ℂ) *
                eChar (θ * ((Sec5b.tag v p).form.eval (2 * xy.1) xy.2 : ℝ))
            else 0) := by
    intro p xy
    by_cases h0 : Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) = 0
    · simp [h0]
    · have hy0 : xy.2 ≠ 0 := (hmemB xy h0).2
      have hgcd0 : Int.gcd (2 * xy.1) xy.2 ≠ 0 := by
        intro h
        exact hy0 (Int.gcd_eq_zero_iff.mp h).2
      have hset :
          ((Int.gcd (2 * xy.1) xy.2).divisors.filter fun u : ℕ => ((u : ℕ) : ℝ) < P.U N) =
          (Finset.Ico 1 ⌈P.U N⌉₊).filter (fun u : ℕ => (u : ℤ) ∣ (2 * xy.1) ∧ (u : ℤ) ∣ xy.2) := by
        ext u
        rw [Finset.mem_filter, Nat.mem_divisors, Finset.mem_filter, Finset.mem_Ico, ← Nat.lt_ceil]
        have hdvd : u ∣ Int.gcd (2 * xy.1) xy.2 ↔ (u : ℤ) ∣ (2 * xy.1) ∧ (u : ℤ) ∣ xy.2 := by
          rw [Int.gcd, Nat.dvd_gcd_iff, Int.natCast_dvd, Int.natCast_dvd]
        rw [hdvd]
        constructor
        · rintro ⟨⟨⟨h1, h2⟩, _⟩, hlt⟩
          have hu0 : u ≠ 0 := by
            intro hu
            rw [hu, Nat.cast_zero, zero_dvd_iff] at h2
            exact hy0 h2
          exact ⟨⟨Nat.one_le_iff_ne_zero.mpr hu0, hlt⟩, ⟨h1, h2⟩⟩
        · rintro ⟨⟨_, hlt⟩, h12⟩
          exact ⟨⟨h12, hgcd0⟩, hlt⟩
      rw [hset, heChar_split p xy]
      simp only [Complex.ofReal_mul, Complex.ofReal_sum,
        Finset.sum_filter, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      split_ifs
      · simp only [Complex.ofReal_intCast]
        ring
      · simp only [Complex.ofReal_zero, mul_zero, zero_mul]
  simp_rw [hterm]
  calc ∑ p ∈ Sec3.familyPairs v P N, ∑ xy ∈ B, ∑ u ∈ Finset.Ico 1 ⌈P.U N⌉₊,
          (ArithmeticFunction.moebius u : ℂ) *
            (eChar (-(((Sec5b.tag v p).shift : ℝ) * θ)) *
              if (u : ℤ) ∣ (2 * xy.1) ∧ (u : ℤ) ∣ xy.2 then
                ((Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) : ℝ) : ℂ) *
                  eChar (θ * ((Sec5b.tag v p).form.eval (2 * xy.1) xy.2 : ℝ))
              else 0)
      = ∑ p ∈ Sec3.familyPairs v P N, ∑ u ∈ Finset.Ico 1 ⌈P.U N⌉₊, ∑ xy ∈ B,
          (ArithmeticFunction.moebius u : ℂ) *
            (eChar (-(((Sec5b.tag v p).shift : ℝ) * θ)) *
              if (u : ℤ) ∣ (2 * xy.1) ∧ (u : ℤ) ∣ xy.2 then
                ((Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) : ℝ) : ℂ) *
                  eChar (θ * ((Sec5b.tag v p).form.eval (2 * xy.1) xy.2 : ℝ))
              else 0) := by
          refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
    _ = ∑ u ∈ Finset.Ico 1 ⌈P.U N⌉₊, ∑ p ∈ Sec3.familyPairs v P N, ∑ xy ∈ B,
          (ArithmeticFunction.moebius u : ℂ) *
            (eChar (-(((Sec5b.tag v p).shift : ℝ) * θ)) *
              if (u : ℤ) ∣ (2 * xy.1) ∧ (u : ℤ) ∣ xy.2 then
                ((Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) : ℝ) : ℂ) *
                  eChar (θ * ((Sec5b.tag v p).form.eval (2 * xy.1) xy.2 : ℝ))
              else 0) := Finset.sum_comm
    _ = ∑ u ∈ Finset.Ico 1 ⌈P.U N⌉₊,
          (ArithmeticFunction.moebius u : ℂ) *
            ∑ p ∈ Sec3.familyPairs v P N,
              eChar (-(((Sec5b.tag v p).shift : ℝ) * θ)) *
                ∑ xy ∈ B,
                  if (u : ℤ) ∣ (2 * xy.1) ∧ (u : ℤ) ∣ xy.2 then
                    ((Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) : ℝ) : ℂ) *
                      eChar (θ * ((Sec5b.tag v p).form.eval (2 * xy.1) xy.2 : ℝ))
                  else 0 := by
          refine Finset.sum_congr rfl fun u _ => ?_
          simp_rw [← Finset.mul_sum]

/-- Paper: §9, eq. (9.1), p. 48.
The Archimedean exponential sum for even $u$ (and also for odd $u$ with even $q_0$ after inserting
the even-coordinate indicator $\mathbf{1}_{2 \mid x'}$):
$$\lambda_f\Big(X, \beta; \xi, \eta, u\Big) :=
\sum_{x, y \in \mathbb{Z}} \Upsilon\Big(\frac{u x}{X}\Big)\Upsilon\Big(\frac{u y}{X}\Big)
e(-\xi x - \eta y)\, e(\beta u^2 f(x, y)).$$ -/
@[expose] noncomputable def lambdaF (f : Sec5b.BinaryQuadForm) (Υ : Sec3.SmoothWeight)
    (X β ξ η : ℝ) (u : ℕ) : ℂ :=
  ∑ᶠ xy : ℤ × ℤ,
    ((Υ ((u : ℝ) * (xy.1 : ℝ) / X) * Υ ((u : ℝ) * (xy.2 : ℝ) / X) : ℝ) : ℂ) *
      eChar (-(ξ * (xy.1 : ℝ)) - η * (xy.2 : ℝ)) *
      eChar (β * ((u : ℝ) ^ 2) * (f.eval xy.1 xy.2 : ℝ))

/-- Paper: §7, p. 40 (odd-$u$ display) & §9, eq. (9.1), p. 48.
Deviation: E-901. The companion Archimedean exponential sum for odd $u$ and odd $q_0$:
$$\lambda_f^{\mathrm{odd}}\Big(X, \beta; \xi, \eta, u\Big) :=
\sum_{x, y \in \mathbb{Z}} \Upsilon\Big(\frac{2 u x}{X}\Big)\Upsilon\Big(\frac{u y}{X}\Big)
e(-\xi x - \eta y)\, e(\beta u^2 f(2x, y)).$$ -/
@[expose] noncomputable def lambdaFOdd (f : Sec5b.BinaryQuadForm) (Υ : Sec3.SmoothWeight)
    (X β ξ η : ℝ) (u : ℕ) : ℂ :=
  ∑ᶠ xy : ℤ × ℤ,
    ((Υ (2 * (u : ℝ) * (xy.1 : ℝ) / X) * Υ ((u : ℝ) * (xy.2 : ℝ) / X) : ℝ) : ℂ) *
      eChar (-(ξ * (xy.1 : ℝ)) - η * (xy.2 : ℝ)) *
      eChar (β * ((u : ℝ) ^ 2) * (f.eval (2 * xy.1) xy.2 : ℝ))

/-- Paper: §9, eq. (9.1), p. 48.
Deviation: E-901. Effective Archimedean sum unifying even and odd $u$:
equals `lambdaFOdd` at $(n/q_0, m/q_0)$ when both $u$ and $q_0$ are odd, and `lambdaF`
at $(n/q_0, m/q_0)$ otherwise. -/
@[expose] noncomputable def lambdaEff (f : Sec5b.BinaryQuadForm) (Υ : Sec3.SmoothWeight)
    (X β : ℝ) (q u : ℕ) (n m : ℤ) : ℂ :=
  let q₀ := q0Val q u
  if Odd u ∧ Odd q₀ then
    lambdaFOdd f Υ X β ((n : ℝ) / (q₀ : ℝ)) ((m : ℝ) / (q₀ : ℝ)) u
  else
    lambdaF f Υ X β ((n : ℝ) / (q₀ : ℝ)) ((m : ℝ) / (q₀ : ℝ)) u

/-! ### 3. Effective modular sums `SfEff`, `SsumEff`, and completion (eq. 9.2) -/

/-- Paper: §9, eqs. (9.2), (9.9)–(9.12), pp. 48–51.
Deviation: E-901. Dual second-coordinate multiplier accommodating the odd-$u$, odd-$q_0$
substitution $\ell \mapsto 2\ell \bmod q_0$ (which sends $m \mapsto 2m$ while preserving
`f(2k, 2ℓ) = 4 f(k, ℓ)`). Equals $2m$ when both $u$ and $q_0$ are odd, and $m$ otherwise. -/
@[expose] def effM (u q₀ : ℕ) (m : ℤ) : ℤ :=
  if Odd u ∧ Odd q₀ then 2 * m else m

/-- Paper: §9, eq. (9.2), p. 48.
Deviation: E-901. Effective single-form modular exponential sum unifying all parities of
$(u, q_0)$ in terms of `Apollonian.Sec5b.Sf`:
* even $u$: $\mathcal{S}_f(q_0, r u_0; n, m)$;
* odd $u$, odd $q_0$: $\mathcal{S}_f(q_0, r (4 u_0); n, 2 m)$ (via $\ell \mapsto 2\ell \bmod q_0$);
* odd $u$, even $q_0$: $\frac{1}{2}\big(\mathcal{S}_f(q_0, r u_0; n, m) +
  \mathcal{S}_f(q_0, r u_0; n + q_0/2, m)\big)$ (via $\mathbf{1}_{2 \mid k} = \frac{1 + (-1)^k}{2}$). -/
@[expose] noncomputable def SfEff (f : Sec5b.BinaryQuadForm) (q u : ℕ) (r n m : ℤ) : ℂ :=
  let q₀ := q0Val q u
  let u₀ : ℤ := (u0Val q u : ℤ)
  if Even u then
    Sec5b.Sf f q₀ (r * u₀) n m
  else if Odd q₀ then
    Sec5b.Sf f q₀ (r * (4 * u₀)) n (2 * m)
  else
    ((1 : ℂ) / 2) *
      (Sec5b.Sf f q₀ (r * u₀) n m +
       Sec5b.Sf f q₀ (r * u₀) (n + ((q₀ / 2 : ℕ) : ℤ)) m)

/-- Paper: §9, eq. (9.4), p. 48 (cf. eq. (5.30), p. 31).
Deviation: E-901. Effective averaged pair exponential sum unifying all parities of $(u, q_0)$
in terms of `Apollonian.Sec5b.Ssum`:
* even $u$: $\mathcal{S}(q, q_0, \mathfrak{f}, \mathfrak{f}', n, m, n', m'; u_0)$;
* odd $u$, odd $q_0$: $\mathcal{S}(q, q_0, \mathfrak{f}, \mathfrak{f}', n, 2m, n', 2m'; 4 u_0)$;
* odd $u$, even $q_0$: the $1/4$-average of $\mathcal{S}(q, q_0, \mathfrak{f}, \mathfrak{f}',
  n + \varepsilon q_0/2, m, n' + \varepsilon' q_0/2, m'; u_0)$ over $\varepsilon, \varepsilon' \in \{0, 1\}$. -/
@[expose] noncomputable def SsumEff (q u : ℕ) (frakF frakF' : Sec5b.ShiftedQuadForm)
    (n m n' m' : ℤ) : ℂ :=
  let q₀ := q0Val q u
  let u₀ : ℤ := (u0Val q u : ℤ)
  if Even u then
    Sec5b.Ssum q q₀ frakF frakF' n m n' m' u₀
  else if Odd q₀ then
    Sec5b.Ssum q q₀ frakF frakF' n (2 * m) n' (2 * m') (4 * u₀)
  else
    ((1 : ℂ) / 4) *
      (Sec5b.Ssum q q₀ frakF frakF' n m n' m' u₀ +
       Sec5b.Ssum q q₀ frakF frakF' (n + ((q₀ / 2 : ℕ) : ℤ)) m n' m' u₀ +
       Sec5b.Ssum q q₀ frakF frakF' n m (n' + ((q₀ / 2 : ℕ) : ℤ)) m' u₀ +
       Sec5b.Ssum q q₀ frakF frakF' (n + ((q₀ / 2 : ℕ) : ℤ)) m
         (n' + ((q₀ / 2 : ℕ) : ℤ)) m' u₀)

/-- Paper: §9, eq. (9.4), p. 48.
Exact identity expressing `SsumEff` as the reduced-residue average
$\sum'_{r \bmod q} \mathcal{S}_f^{\mathrm{eff}} \overline{\mathcal{S}_{f'}^{\mathrm{eff}}}
e_q(r(a' - a))$ for all $1 \le q$, $1 \le u$, and all parities of $(u, q_0)$. -/
theorem SsumEff_eq_sum_SfEff (q u : ℕ) (_hq : 1 ≤ q) (_hu : 1 ≤ u)
    (frakF frakF' : Sec5b.ShiftedQuadForm)
    (n m n' m' : ℤ) :
    SsumEff q u frakF frakF' n m n' m' =
      ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
        SfEff frakF.form q u (r : ℤ) n m *
          starRingEnd ℂ (SfEff frakF'.form q u (r : ℤ) n' m') *
          eqChar q ((r : ℤ) * (frakF'.shift - frakF.shift)) := by
  by_cases he : Even u
  · simp only [SsumEff, SfEff, he, ↓reduceIte, Sec5b.Ssum]
  · by_cases ho : Odd (q0Val q u)
    · simp only [SsumEff, SfEff, he, ho, ↓reduceIte, Sec5b.Ssum]
    · simp only [SsumEff, SfEff, he, ho, ↓reduceIte, Sec5b.Ssum]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [map_mul, map_add, map_div₀, map_one, map_ofNat]
      ring

section CompletionHelpers

private theorem eChar_add (x y : ℝ) : eChar (x + y) = eChar x * eChar y := by
  unfold eChar
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem eChar_int (k : ℤ) : eChar (k : ℝ) = 1 := by
  unfold eChar
  rw [Complex.ofReal_intCast]
  have h : (2 : ℂ) * ↑Real.pi * Complex.I * (k : ℂ) = (k : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    ring
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I k

private theorem eqChar_add (q : ℕ) (x y : ℤ) : eqChar q (x + y) = eqChar q x * eqChar q y := by
  unfold eqChar
  rw [Int.cast_add, add_div, eChar_add]

private theorem eqChar_eq_one_iff {q : ℕ} (hq : 1 ≤ q) (a : ℤ) :
    eqChar q a = 1 ↔ (q : ℤ) ∣ a := by
  have hq_ne : (q : ℝ) ≠ 0 := by positivity
  unfold eqChar eChar
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    have h2piI : (2 : ℂ) * ↑Real.pi * Complex.I ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have h1 : (2 : ℂ) * ↑Real.pi * Complex.I * (((a : ℝ) / (q : ℝ) : ℝ) : ℂ) =
        (2 : ℂ) * ↑Real.pi * Complex.I * ((k : ℝ) : ℂ) := by
      rw [hk, Complex.ofReal_intCast]
      ring
    have h2 : (((a : ℝ) / (q : ℝ) : ℝ) : ℂ) = ((k : ℝ) : ℂ) :=
      mul_left_cancel₀ h2piI h1
    have h3 : (a : ℝ) / (q : ℝ) = (k : ℝ) := Complex.ofReal_injective h2
    have h4 : (a : ℝ) = (q : ℝ) * (k : ℝ) := by
      rw [div_eq_iff hq_ne] at h3
      linarith
    have h5 : a = (q : ℤ) * k := by exact_mod_cast h4
    exact ⟨k, h5⟩
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    have hcast : (((q : ℤ) * k : ℤ) : ℝ) / (q : ℝ) = (k : ℝ) := by
      push_cast
      exact mul_div_cancel_left₀ (k : ℝ) hq_ne
    rw [hcast, Complex.ofReal_intCast]
    ring

private theorem eqChar_congr {q : ℕ} (hq : 1 ≤ q) {x y : ℤ} (h : x ≡ y [ZMOD (q : ℤ)]) :
    eqChar q x = eqChar q y := by
  have hdvd : (q : ℤ) ∣ (x - y) := Int.modEq_iff_dvd.mp h.symm
  have h1 : eqChar q (x - y) = 1 := (eqChar_eq_one_iff hq _).mpr hdvd
  calc eqChar q x = eqChar q ((x - y) + y) := by ring_nf
    _ = eqChar q (x - y) * eqChar q y := eqChar_add q (x - y) y
    _ = eqChar q y := by rw [h1, one_mul]

private theorem eqChar_pow (q : ℕ) (a : ℤ) (j : ℕ) :
    eqChar q ((j : ℤ) * a) = eqChar q a ^ j := by
  induction j with
  | zero =>
    unfold eqChar eChar
    simp
  | succ j ih =>
    rw [Nat.cast_succ, add_mul, one_mul, eqChar_add, ih, pow_succ]

private theorem sum_symRes_eqChar {q₀ : ℕ} (hq₀ : 1 ≤ q₀) (a : ℤ) :
    ∑ n ∈ symRes q₀, eqChar q₀ (n * a) = if (q₀ : ℤ) ∣ a then (q₀ : ℂ) else 0 := by
  set L : ℤ := -((q₀ / 2 : ℕ) : ℤ)
  have hbij : ∑ n ∈ symRes q₀, eqChar q₀ (n * a) =
      ∑ j ∈ Finset.range q₀, eqChar q₀ ((L + (j : ℤ)) * a) := by
    refine (Finset.sum_nbij (fun j : ℕ => L + (j : ℤ)) ?_ ?_ ?_ ?_).symm
    · intro j hj
      rw [Finset.mem_range] at hj
      unfold symRes
      rw [Finset.mem_Ico]
      omega
    · intro j₁ _ j₂ _ h
      dsimp only [L] at h
      omega
    · intro n hn
      rw [Finset.mem_coe] at hn
      unfold symRes at hn
      rw [Finset.mem_Ico] at hn
      refine ⟨(n - L).toNat, Finset.mem_coe.mpr (Finset.mem_range.mpr (by dsimp only [L]; omega)), ?_⟩
      dsimp only [L]
      omega
    · intro _ _
      rfl
  rw [hbij]
  have hfactor : ∑ j ∈ Finset.range q₀, eqChar q₀ ((L + (j : ℤ)) * a) =
      eqChar q₀ (L * a) * ∑ j ∈ Finset.range q₀, eqChar q₀ a ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [add_mul, eqChar_add, eqChar_pow]
  rw [hfactor]
  by_cases hdvd : (q₀ : ℤ) ∣ a
  · have h1 : eqChar q₀ a = 1 := (eqChar_eq_one_iff hq₀ a).mpr hdvd
    have hL : eqChar q₀ (L * a) = 1 :=
      (eqChar_eq_one_iff hq₀ (L * a)).mpr (dvd_mul_of_dvd_right hdvd L)
    simp only [hdvd, ↓reduceIte, h1, hL, one_mul, one_pow, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one]
  · simp only [hdvd, ↓reduceIte]
    have hne : eqChar q₀ a ≠ 1 := fun h => hdvd ((eqChar_eq_one_iff hq₀ a).mp h)
    have hpow : eqChar q₀ a ^ q₀ = 1 := by
      rw [← eqChar_pow]
      exact (eqChar_eq_one_iff hq₀ _).mpr (dvd_mul_right _ _)
    have hgeom : (∑ j ∈ Finset.range q₀, eqChar q₀ a ^ j) * (eqChar q₀ a - 1) = 0 := by
      rw [geom_sum_mul, hpow, sub_self]
    have hsum0 : ∑ j ∈ Finset.range q₀, eqChar q₀ a ^ j = 0 :=
      (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hne)
    rw [hsum0, mul_zero]

private theorem sum_range_ite_dvd {q₀ : ℕ} (hq₀ : 1 ≤ q₀) (x : ℤ) (F : ℤ → ℂ)
    (hper : ∀ a b : ℤ, a ≡ b [ZMOD (q₀ : ℤ)] → F a = F b) :
    ∑ k ∈ Finset.range q₀, (if (q₀ : ℤ) ∣ ((k : ℤ) - x) then F (k : ℤ) else 0) = F x := by
  have hq₀_pos : (0 : ℤ) < (q₀ : ℤ) := by omega
  set k₀ : ℕ := (x % (q₀ : ℤ)).toNat
  have hk₀_nonneg : 0 ≤ x % (q₀ : ℤ) := Int.emod_nonneg x (ne_of_gt hq₀_pos)
  have hk₀_lt : x % (q₀ : ℤ) < (q₀ : ℤ) := Int.emod_lt_of_pos x hq₀_pos
  have hk₀_cast : (k₀ : ℤ) = x % (q₀ : ℤ) := Int.toNat_of_nonneg hk₀_nonneg
  have hk₀_lt_nat : k₀ < q₀ := by omega
  have hk₀_mem : k₀ ∈ Finset.range q₀ := Finset.mem_range.mpr hk₀_lt_nat
  have hk₀_mod : (k₀ : ℤ) ≡ x [ZMOD (q₀ : ℤ)] := by
    rw [hk₀_cast]
    exact Int.mod_modEq x (q₀ : ℤ)
  rw [Finset.sum_eq_single k₀]
  · have hdvd : (q₀ : ℤ) ∣ ((k₀ : ℤ) - x) := Int.modEq_iff_dvd.mp hk₀_mod.symm
    simp only [hdvd, ↓reduceIte]
    exact hper (k₀ : ℤ) x hk₀_mod
  · intro k hk hne
    rw [Finset.mem_range] at hk
    have hndvd : ¬ (q₀ : ℤ) ∣ ((k : ℤ) - x) := by
      intro hdvd
      have hmod : (k : ℤ) ≡ (k₀ : ℤ) [ZMOD (q₀ : ℤ)] :=
        (Int.modEq_iff_dvd.mpr hdvd).symm.trans hk₀_mod.symm
      have h1 : (k : ℤ) % (q₀ : ℤ) = (k : ℤ) :=
        Int.emod_eq_of_lt (Nat.cast_nonneg k) (by exact_mod_cast hk)
      have h2 : (k₀ : ℤ) % (q₀ : ℤ) = (k₀ : ℤ) :=
        Int.emod_eq_of_lt (Nat.cast_nonneg k₀) (by exact_mod_cast hk₀_lt_nat)
      have heq : (k : ℤ) = (k₀ : ℤ) := by
        have hm : (k : ℤ) % (q₀ : ℤ) = (k₀ : ℤ) % (q₀ : ℤ) := hmod
        linarith
      exact hne (by exact_mod_cast heq)
    simp only [hndvd, ↓reduceIte]
  · intro hnot
    exact absurd hk₀_mem hnot

private theorem fourier_inversion_2d {q₀ : ℕ} (hq₀ : 1 ≤ q₀) (g : ℤ → ℤ → ℂ)
    (hper : ∀ k k' l l' : ℤ,
      k ≡ k' [ZMOD (q₀ : ℤ)] → l ≡ l' [ZMOD (q₀ : ℤ)] → g k l = g k' l')
    (x y : ℤ) :
    ∑ n ∈ symRes q₀, ∑ m ∈ symRes q₀,
      eqChar q₀ (-(n * x + m * y)) *
        ((1 / ((q₀ : ℂ) ^ 2)) *
          ∑ k ∈ Finset.range q₀, ∑ l ∈ Finset.range q₀,
            g (k : ℤ) (l : ℤ) * eqChar q₀ (n * (k : ℤ) + m * (l : ℤ))) =
    g x y := by
  have hq₀_ne : (q₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hstep1 :
      ∑ n ∈ symRes q₀, ∑ m ∈ symRes q₀,
        eqChar q₀ (-(n * x + m * y)) *
          ((1 / ((q₀ : ℂ) ^ 2)) *
            ∑ k ∈ Finset.range q₀, ∑ l ∈ Finset.range q₀,
              g (k : ℤ) (l : ℤ) * eqChar q₀ (n * (k : ℤ) + m * (l : ℤ))) =
      (1 / ((q₀ : ℂ) ^ 2)) *
        ∑ k ∈ Finset.range q₀, ∑ l ∈ Finset.range q₀,
          g (k : ℤ) (l : ℤ) *
            (∑ n ∈ symRes q₀, eqChar q₀ (n * ((k : ℤ) - x))) *
            (∑ m ∈ symRes q₀, eqChar q₀ (m * ((l : ℤ) - y))) := by
    have hinner : ∀ n m : ℤ,
        eqChar q₀ (-(n * x + m * y)) *
          ((1 / ((q₀ : ℂ) ^ 2)) *
            ∑ k ∈ Finset.range q₀, ∑ l ∈ Finset.range q₀,
              g (k : ℤ) (l : ℤ) * eqChar q₀ (n * (k : ℤ) + m * (l : ℤ))) =
        (1 / ((q₀ : ℂ) ^ 2)) *
          ∑ k ∈ Finset.range q₀, ∑ l ∈ Finset.range q₀,
            g (k : ℤ) (l : ℤ) *
              eqChar q₀ (n * ((k : ℤ) - x)) * eqChar q₀ (m * ((l : ℤ) - y)) := by
      intro n m
      rw [← mul_assoc, mul_comm (eqChar q₀ _), mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hphase :
          eqChar q₀ (-(n * x + m * y)) * eqChar q₀ (n * (k : ℤ) + m * (l : ℤ)) =
            eqChar q₀ (n * ((k : ℤ) - x)) * eqChar q₀ (m * ((l : ℤ) - y)) := by
        rw [← eqChar_add, ← eqChar_add]
        congr 1
        ring
      calc eqChar q₀ (-(n * x + m * y)) *
            (g (k : ℤ) (l : ℤ) * eqChar q₀ (n * (k : ℤ) + m * (l : ℤ)))
          = g (k : ℤ) (l : ℤ) *
              (eqChar q₀ (-(n * x + m * y)) * eqChar q₀ (n * (k : ℤ) + m * (l : ℤ))) := by ring
        _ = g (k : ℤ) (l : ℤ) *
              (eqChar q₀ (n * ((k : ℤ) - x)) * eqChar q₀ (m * ((l : ℤ) - y))) := by rw [hphase]
        _ = g (k : ℤ) (l : ℤ) *
              eqChar q₀ (n * ((k : ℤ) - x)) * eqChar q₀ (m * ((l : ℤ) - y)) := by ring
    simp_rw [hinner, ← Finset.mul_sum]
    congr 1
    calc ∑ n ∈ symRes q₀, ∑ m ∈ symRes q₀, ∑ k ∈ Finset.range q₀, ∑ l ∈ Finset.range q₀,
            g (k : ℤ) (l : ℤ) *
              eqChar q₀ (n * ((k : ℤ) - x)) * eqChar q₀ (m * ((l : ℤ) - y))
        = ∑ n ∈ symRes q₀, ∑ k ∈ Finset.range q₀, ∑ m ∈ symRes q₀, ∑ l ∈ Finset.range q₀,
            g (k : ℤ) (l : ℤ) *
              eqChar q₀ (n * ((k : ℤ) - x)) * eqChar q₀ (m * ((l : ℤ) - y)) := by
            refine Finset.sum_congr rfl fun n _ => Finset.sum_comm
      _ = ∑ k ∈ Finset.range q₀, ∑ n ∈ symRes q₀, ∑ m ∈ symRes q₀, ∑ l ∈ Finset.range q₀,
            g (k : ℤ) (l : ℤ) *
              eqChar q₀ (n * ((k : ℤ) - x)) * eqChar q₀ (m * ((l : ℤ) - y)) := Finset.sum_comm
      _ = ∑ k ∈ Finset.range q₀, ∑ n ∈ symRes q₀, ∑ l ∈ Finset.range q₀, ∑ m ∈ symRes q₀,
            g (k : ℤ) (l : ℤ) *
              eqChar q₀ (n * ((k : ℤ) - x)) * eqChar q₀ (m * ((l : ℤ) - y)) := by
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun n _ => Finset.sum_comm
      _ = ∑ k ∈ Finset.range q₀, ∑ l ∈ Finset.range q₀, ∑ n ∈ symRes q₀, ∑ m ∈ symRes q₀,
            g (k : ℤ) (l : ℤ) *
              eqChar q₀ (n * ((k : ℤ) - x)) * eqChar q₀ (m * ((l : ℤ) - y)) := by
            refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
      _ = ∑ k ∈ Finset.range q₀, ∑ l ∈ Finset.range q₀,
            g (k : ℤ) (l : ℤ) *
              (∑ n ∈ symRes q₀, eqChar q₀ (n * ((k : ℤ) - x))) *
              (∑ m ∈ symRes q₀, eqChar q₀ (m * ((l : ℤ) - y))) := by
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [hstep1]
  simp_rw [sum_symRes_eqChar hq₀]
  have hcancel :
      (1 / ((q₀ : ℂ) ^ 2)) *
        ∑ k ∈ Finset.range q₀, ∑ l ∈ Finset.range q₀,
          g (k : ℤ) (l : ℤ) *
            (if (q₀ : ℤ) ∣ ((k : ℤ) - x) then (q₀ : ℂ) else 0) *
            (if (q₀ : ℤ) ∣ ((l : ℤ) - y) then (q₀ : ℂ) else 0) =
      ∑ k ∈ Finset.range q₀,
        if (q₀ : ℤ) ∣ ((k : ℤ) - x) then
          ∑ l ∈ Finset.range q₀,
            if (q₀ : ℤ) ∣ ((l : ℤ) - y) then g (k : ℤ) (l : ℤ) else 0
        else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : (q₀ : ℤ) ∣ ((k : ℤ) - x)
    · simp only [hk, ↓reduceIte, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hl : (q₀ : ℤ) ∣ ((l : ℤ) - y)
      · simp only [hl, ↓reduceIte]
        field_simp [hq₀_ne]
      · simp only [hl, ↓reduceIte, mul_zero]
    · simp only [hk, ↓reduceIte, mul_zero, zero_mul, Finset.sum_const_zero]
  rw [hcancel]
  have hinner_l : ∀ k : ℤ,
      ∑ l ∈ Finset.range q₀, (if (q₀ : ℤ) ∣ ((l : ℤ) - y) then g k (l : ℤ) else 0) = g k y :=
    fun k => sum_range_ite_dvd hq₀ y (fun l => g k l)
      (fun a b hab => hper k k a b (Int.ModEq.refl k) hab)
  simp_rw [hinner_l]
  exact sum_range_ite_dvd hq₀ x (fun k => g k y)
    (fun a b hab => hper a b y y hab (Int.ModEq.refl y))

private theorem sum_range_two_mul {q₀ : ℕ} (hq₀ : 1 ≤ q₀) (hodd : Odd q₀) (h : ℤ → ℂ)
    (hper : ∀ a b : ℤ, a ≡ b [ZMOD (q₀ : ℤ)] → h a = h b) :
    ∑ l ∈ Finset.range q₀, h (2 * (l : ℤ)) = ∑ l ∈ Finset.range q₀, h (l : ℤ) := by
  have hcop : Nat.Coprime 2 q₀ := Nat.coprime_two_left.mpr hodd
  have hinj : Set.InjOn (fun l : ℕ => (2 * l) % q₀) (Finset.range q₀ : Set ℕ) := by
    intro l₁ hl₁ l₂ hl₂ heq
    rw [Finset.mem_coe, Finset.mem_range] at hl₁ hl₂
    have hmod : 2 * l₁ ≡ 2 * l₂ [MOD q₀] := heq
    have hmod' : l₁ ≡ l₂ [MOD q₀] := hmod.cancel_left_of_coprime hcop.symm
    change l₁ % q₀ = l₂ % q₀ at hmod'
    rw [Nat.mod_eq_of_lt hl₁, Nat.mod_eq_of_lt hl₂] at hmod'
    exact hmod'
  have hsub : (Finset.range q₀).image (fun l : ℕ => (2 * l) % q₀) ⊆ Finset.range q₀ := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨l, _, rfl⟩
    exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
  have himg : (Finset.range q₀).image (fun l : ℕ => (2 * l) % q₀) = Finset.range q₀ :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injOn hinj])
  calc ∑ l ∈ Finset.range q₀, h (2 * (l : ℤ))
      = ∑ l ∈ Finset.range q₀, h (((2 * l) % q₀ : ℕ) : ℤ) := by
          refine Finset.sum_congr rfl fun l _ => ?_
          apply hper
          have hmod : (2 * l : ℕ) ≡ (2 * l) % q₀ [MOD q₀] := (Nat.mod_modEq (2 * l) q₀).symm
          have hmodZ : ((2 * l : ℕ) : ℤ) ≡ (((2 * l) % q₀ : ℕ) : ℤ) [ZMOD (q₀ : ℤ)] :=
            Int.natCast_modEq_iff.mpr hmod
          simpa [Nat.cast_mul, Nat.cast_ofNat] using hmodZ
    _ = ∑ l ∈ (Finset.range q₀).image (fun l : ℕ => (2 * l) % q₀), h (l : ℤ) :=
          (Finset.sum_image (f := fun l : ℕ => h (l : ℤ)) hinj).symm
    _ = ∑ l ∈ Finset.range q₀, h (l : ℤ) := by rw [himg]

private theorem smoothWeight_prod_support_box (Υ : Sec3.SmoothWeight)
    {X c₁ c₂ : ℝ} (hX : 0 < X) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    ∀ xy : ℤ × ℤ, Υ (c₁ * (xy.1 : ℝ) / X) * Υ (c₂ * (xy.2 : ℝ) / X) ≠ 0 →
      xy ∈ Finset.Icc (0 : ℤ) ⌈2 * X / c₁⌉ ×ˢ Finset.Icc (0 : ℤ) ⌈2 * X / c₂⌉ := by
  intro xy hne
  have h1 : Υ (c₁ * (xy.1 : ℝ) / X) ≠ 0 := left_ne_zero_of_mul hne
  have h2 : Υ (c₂ * (xy.2 : ℝ) / X) ≠ 0 := right_ne_zero_of_mul hne
  have hI1 : c₁ * (xy.1 : ℝ) / X ∈ Set.Icc (1 : ℝ) 2 :=
    Υ.tsupport_subset (subset_tsupport _ h1)
  have hI2 : c₂ * (xy.2 : ℝ) / X ∈ Set.Icc (1 : ℝ) 2 :=
    Υ.tsupport_subset (subset_tsupport _ h2)
  rw [Set.mem_Icc, le_div_iff₀ hX, div_le_iff₀ hX] at hI1 hI2
  have hx0 : (0 : ℤ) ≤ xy.1 := by
    have : (0 : ℝ) ≤ (xy.1 : ℝ) := by nlinarith
    exact_mod_cast this
  have hx1 : xy.1 ≤ ⌈2 * X / c₁⌉ := by
    have hle : (xy.1 : ℝ) ≤ 2 * X / c₁ := (le_div_iff₀ hc₁).mpr (by linarith)
    have : (xy.1 : ℝ) ≤ (⌈2 * X / c₁⌉ : ℝ) := hle.trans (Int.le_ceil _)
    exact_mod_cast this
  have hy0 : (0 : ℤ) ≤ xy.2 := by
    have : (0 : ℝ) ≤ (xy.2 : ℝ) := by nlinarith
    exact_mod_cast this
  have hy1 : xy.2 ≤ ⌈2 * X / c₂⌉ := by
    have hle : (xy.2 : ℝ) ≤ 2 * X / c₂ := (le_div_iff₀ hc₂).mpr (by linarith)
    have : (xy.2 : ℝ) ≤ (⌈2 * X / c₂⌉ : ℝ) := hle.trans (Int.le_ceil _)
    exact_mod_cast this
  exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hx0, hx1⟩, Finset.mem_Icc.mpr ⟨hy0, hy1⟩⟩

private theorem finsum_eq_sum_reindex (F : ℤ × ℤ → ℂ) (φ : ℤ × ℤ → ℤ × ℤ)
    (hφ : Function.Injective φ) (S : Finset (ℤ × ℤ))
    (hsupp : ∀ y, F y ≠ 0 → ∃ x ∈ S, φ x = y) :
    (∑ᶠ y, F y) = ∑ x ∈ S, F (φ x) := by
  have hsub : Function.support F ⊆ (S.image φ : Set (ℤ × ℤ)) := by
    intro y hy
    rw [Function.mem_support] at hy
    rcases hsupp y hy with ⟨x, hx, rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem φ hx)
  rw [finsum_eq_sum_of_support_subset F hsub]
  exact Finset.sum_image (fun a _ b _ h => hφ h)

private theorem bqf_eval_mul (f : Sec5b.BinaryQuadForm) (c x y : ℤ) :
    f.eval (c * x) (c * y) = c ^ 2 * f.eval x y := by
  unfold Sec5b.BinaryQuadForm.eval
  ring

private theorem bqf_eval_modEq (f : Sec5b.BinaryQuadForm) {q₀ : ℕ} {x x' y y' : ℤ}
    (hx : x ≡ x' [ZMOD (q₀ : ℤ)]) (hy : y ≡ y' [ZMOD (q₀ : ℤ)]) :
    f.eval x y ≡ f.eval x' y' [ZMOD (q₀ : ℤ)] := by
  unfold Sec5b.BinaryQuadForm.eval
  exact (((Int.ModEq.refl f.A).mul (hx.pow 2)).add
    (((Int.ModEq.refl (2 * f.B)).mul hx).mul hy)).add
    ((Int.ModEq.refl f.C).mul (hy.pow 2))

private theorem eChar_r_div_q_mul_u_sq {q u : ℕ} (hq : 1 ≤ q) (r z : ℤ) :
    eChar (((r : ℝ) / (q : ℝ)) * (((u : ℝ) ^ 2) * (z : ℝ))) =
      eqChar (q0Val q u) (r * (u0Val q u : ℤ) * z) := by
  have hqT_pos : (0 : ℝ) < (qTilde q u : ℝ) := by
    exact_mod_cast Nat.gcd_pos_of_pos_right (u ^ 2) (by omega : 0 < q)
  have hq0_pos : (0 : ℝ) < (q0Val q u : ℝ) := by exact_mod_cast q0Val_pos hq
  have hq_mul : (qTilde q u : ℝ) * (q0Val q u : ℝ) = (q : ℝ) := by
    exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_right (u ^ 2) q)
  have hu_mul : (qTilde q u : ℝ) * (u0Val q u : ℝ) = (u : ℝ) ^ 2 := by
    exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_left (u ^ 2) q)
  unfold eqChar
  congr 1
  rw [← hq_mul, ← hu_mul]
  push_cast
  field_simp [hqT_pos.ne', hq0_pos.ne']

private theorem eqChar_half_even {q₀ : ℕ} (hq₀ : 1 ≤ q₀) (heven : Even q₀) (k : ℤ) :
    ((1 : ℂ) / 2) * (1 + eqChar q₀ (((q₀ / 2 : ℕ) : ℤ) * k)) =
      if (2 : ℤ) ∣ k then 1 else 0 := by
  rcases heven with ⟨t, rfl⟩
  have hhalf : ((((t + t) / 2 : ℕ) : ℤ) * k : ℝ) / ((t + t : ℕ) : ℝ) = (k : ℝ) / 2 := by
    have ht_ne : (t : ℝ) ≠ 0 := by
      have : 1 ≤ t := by omega
      positivity
    have hdiv : (t + t) / 2 = t := by omega
    rw [hdiv]
    push_cast
    field_simp [ht_ne]
    ring
  have heq : eqChar (t + t) ((((t + t) / 2 : ℕ) : ℤ) * k) = eChar ((k : ℝ) / 2) := by
    unfold eqChar
    rw [Int.cast_mul, hhalf]
  rw [heq]
  by_cases hk : (2 : ℤ) ∣ k
  · simp only [hk, ↓reduceIte]
    rcases hk with ⟨m, rfl⟩
    have hcast : ((2 * m : ℤ) : ℝ) / 2 = (m : ℝ) := by push_cast; ring
    rw [hcast, eChar_int]
    ring
  · simp only [hk, ↓reduceIte]
    have hodd_k : k = 2 * (k / 2) + 1 := by omega
    have hcast : (k : ℝ) / 2 = ((k / 2 : ℤ) : ℝ) + (1 : ℝ) / 2 := by
      conv_lhs => rw [hodd_k]
      push_cast
      ring
    have hehalf : eChar ((1 : ℝ) / 2) = -1 := by
      unfold eChar
      have harg : (2 : ℂ) * ↑Real.pi * Complex.I * (((1 : ℝ) / 2 : ℝ) : ℂ) =
          ↑Real.pi * Complex.I := by
        push_cast
        ring
      rw [harg]
      exact Complex.exp_pi_mul_I
    rw [hcast, eChar_add, eChar_int, hehalf]
    ring

end CompletionHelpers

/-- Paper: §9, eq. (9.2), p. 48.
Deviation: E-901. Exact completion identity using symmetric residues `symRes q₀` and handling
both even and odd $u \ge 1$:
$$\widehat{\mathcal{R}}_{f, u}\Big(\frac{r}{q} + \beta\Big) =
\sum_{n, m \in \mathrm{symRes}(q_0)} \lambda_{\mathrm{eff}}(f, X, \beta; q, u, n, m)\,
\mathcal{S}_f^{\mathrm{eff}}(q, u, r, n, m).$$ -/
theorem completion_eq (f : Sec5b.BinaryQuadForm) (Υ : Sec3.SmoothWeight)
    {X : ℝ} (hX : 0 < X) (β : ℝ) (q u : ℕ) (hq : 1 ≤ q) (hu : 1 ≤ u) (r : ℤ) :
    Rfu_hat f Υ X u ((r : ℝ) / (q : ℝ) + β) =
      ∑ n ∈ symRes (q0Val q u), ∑ m ∈ symRes (q0Val q u),
        lambdaEff f Υ X β q u n m * SfEff f q u r n m := by
  set q₀ : ℕ := q0Val q u with hq₀_def
  set u₀ : ℤ := (u0Val q u : ℤ) with hu₀_def
  have hq₀ : 1 ≤ q₀ := q0Val_pos hq
  have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu
  have h2u_pos : (0 : ℝ) < 2 * (u : ℝ) := by positivity
  set B_even : Finset (ℤ × ℤ) :=
    Finset.Icc (0 : ℤ) ⌈2 * X / (u : ℝ)⌉ ×ˢ Finset.Icc (0 : ℤ) ⌈2 * X / (u : ℝ)⌉
  set B_odd : Finset (ℤ × ℤ) :=
    Finset.Icc (0 : ℤ) ⌈2 * X / (2 * (u : ℝ))⌉ ×ˢ Finset.Icc (0 : ℤ) ⌈2 * X / (u : ℝ)⌉
  have hlambdaF_sum : ∀ n m : ℤ,
      lambdaF f Υ X β ((n : ℝ) / (q₀ : ℝ)) ((m : ℝ) / (q₀ : ℝ)) u =
      ∑ xy ∈ B_even,
        ((Υ ((u : ℝ) * (xy.1 : ℝ) / X) * Υ ((u : ℝ) * (xy.2 : ℝ) / X) : ℝ) : ℂ) *
          eChar (β * ((u : ℝ) ^ 2) * (f.eval xy.1 xy.2 : ℝ)) *
          eqChar q₀ (-(n * xy.1 + m * xy.2)) := by
    intro n m
    unfold lambdaF
    rw [finsum_eq_sum_of_support_subset _ (fun xy hxy => by
      rw [Function.mem_support] at hxy
      have hne : Υ ((u : ℝ) * (xy.1 : ℝ) / X) * Υ ((u : ℝ) * (xy.2 : ℝ) / X) ≠ 0 := by
        intro h0; apply hxy; simp [h0]
      exact smoothWeight_prod_support_box Υ hX hu_pos hu_pos xy hne)]
    refine Finset.sum_congr rfl fun xy _ => ?_
    have hphase : eChar (-((n : ℝ) / (q₀ : ℝ) * (xy.1 : ℝ)) - (m : ℝ) / (q₀ : ℝ) * (xy.2 : ℝ)) =
        eqChar q₀ (-(n * xy.1 + m * xy.2)) := by
      unfold eqChar
      congr 1
      push_cast
      ring
    rw [hphase]
    ring
  have hlambdaFOdd_sum : ∀ n m : ℤ,
      lambdaFOdd f Υ X β ((n : ℝ) / (q₀ : ℝ)) ((m : ℝ) / (q₀ : ℝ)) u =
      ∑ xy ∈ B_odd,
        ((Υ (2 * (u : ℝ) * (xy.1 : ℝ) / X) * Υ ((u : ℝ) * (xy.2 : ℝ) / X) : ℝ) : ℂ) *
          eChar (β * ((u : ℝ) ^ 2) * (f.eval (2 * xy.1) xy.2 : ℝ)) *
          eqChar q₀ (-(n * xy.1 + m * xy.2)) := by
    intro n m
    unfold lambdaFOdd
    rw [finsum_eq_sum_of_support_subset _ (fun xy hxy => by
      rw [Function.mem_support] at hxy
      have hne : Υ (2 * (u : ℝ) * (xy.1 : ℝ) / X) * Υ ((u : ℝ) * (xy.2 : ℝ) / X) ≠ 0 := by
        intro h0; apply hxy; simp [h0]
      exact smoothWeight_prod_support_box Υ hX h2u_pos hu_pos xy hne)]
    refine Finset.sum_congr rfl fun xy _ => ?_
    have hphase : eChar (-((n : ℝ) / (q₀ : ℝ) * (xy.1 : ℝ)) - (m : ℝ) / (q₀ : ℝ) * (xy.2 : ℝ)) =
        eqChar q₀ (-(n * xy.1 + m * xy.2)) := by
      unfold eqChar
      congr 1
      push_cast
      ring
    rw [hphase]
    ring
  by_cases he : Even u
  · -- Case 1: Even u
    have hnotOdd : ¬ Odd u := Nat.not_odd_iff_even.mpr he
    rcases he with ⟨u', rfl⟩
    have hu'_pos : 1 ≤ u' := by omega
    have hLHS : Rfu_hat f Υ X (u' + u') ((r : ℝ) / (q : ℝ) + β) =
        ∑ xy ∈ B_even,
          ((Υ (((u' + u' : ℕ) : ℝ) * (xy.1 : ℝ) / X) *
              Υ (((u' + u' : ℕ) : ℝ) * (xy.2 : ℝ) / X) : ℝ) : ℂ) *
            eChar (β * (((u' + u' : ℕ) : ℝ) ^ 2) * (f.eval xy.1 xy.2 : ℝ)) *
            eqChar q₀ (r * u₀ * f.eval xy.1 xy.2) := by
      unfold Rfu_hat
      let φ : ℤ × ℤ → ℤ × ℤ := fun xy => ((u' : ℤ) * xy.1, ((u' + u' : ℕ) : ℤ) * xy.2)
      have hφ_inj : Function.Injective φ := by
        intro a b h
        have h1 : (u' : ℤ) * a.1 = (u' : ℤ) * b.1 := congrArg Prod.fst h
        have h2 : ((u' + u' : ℕ) : ℤ) * a.2 = ((u' + u' : ℕ) : ℤ) * b.2 := congrArg Prod.snd h
        have ha1 : a.1 = b.1 := mul_left_cancel₀ (by omega) h1
        have ha2 : a.2 = b.2 := mul_left_cancel₀ (by omega) h2
        exact Prod.ext ha1 ha2
      rw [finsum_eq_sum_reindex _ φ hφ_inj B_even]
      · refine Finset.sum_congr rfl fun xy _ => ?_
        have hdvd1 : ((u' + u' : ℕ) : ℤ) ∣ 2 * ((u' : ℤ) * xy.1) := by
          refine ⟨xy.1, ?_⟩
          push_cast; ring
        have hdvd2 : ((u' + u' : ℕ) : ℤ) ∣ ((u' + u' : ℕ) : ℤ) * xy.2 := dvd_mul_right _ _
        simp only [φ, hdvd1, hdvd2, and_self, ↓reduceIte]
        have hx_eq : 2 * ((u' : ℤ) * xy.1) = ((u' + u' : ℕ) : ℤ) * xy.1 := by push_cast; ring
        have hx_eq_r : 2 * (((u' : ℤ) * xy.1 : ℤ) : ℝ) / X =
            (((u' + u' : ℕ) : ℝ) * (xy.1 : ℝ) / X) := by push_cast; ring
        have hy_eq_r : ((((u' + u' : ℕ) : ℤ) * xy.2 : ℤ) : ℝ) / X =
            (((u' + u' : ℕ) : ℝ) * (xy.2 : ℝ) / X) := by push_cast; ring
        rw [hx_eq, hx_eq_r, hy_eq_r, bqf_eval_mul]
        have hphase :
            eChar (((r : ℝ) / (q : ℝ) + β) *
              ((((u' + u' : ℕ) : ℤ) ^ 2 * f.eval xy.1 xy.2 : ℤ) : ℝ)) =
            eChar (β * (((u' + u' : ℕ) : ℝ) ^ 2) * (f.eval xy.1 xy.2 : ℝ)) *
              eqChar q₀ (r * u₀ * f.eval xy.1 xy.2) := by
          have harg : ((r : ℝ) / (q : ℝ) + β) *
                ((((u' + u' : ℕ) : ℤ) ^ 2 * f.eval xy.1 xy.2 : ℤ) : ℝ) =
              (β * (((u' + u' : ℕ) : ℝ) ^ 2) * (f.eval xy.1 xy.2 : ℝ)) +
                ((r : ℝ) / (q : ℝ)) * ((((u' + u' : ℕ) : ℝ) ^ 2) * (f.eval xy.1 xy.2 : ℝ)) := by
            push_cast; ring
          rw [harg, eChar_add, eChar_r_div_q_mul_u_sq hq r (f.eval xy.1 xy.2)]
        rw [hphase]
        ring
      · intro y hy
        have hcond : ((u' + u' : ℕ) : ℤ) ∣ (2 * y.1) ∧ ((u' + u' : ℕ) : ℤ) ∣ y.2 := by
          by_contra hc
          apply hy
          simp only [hc, ↓reduceIte]
        have hΥne : Υ (2 * (y.1 : ℝ) / X) * Υ ((y.2 : ℝ) / X) ≠ 0 := by
          intro h0
          apply hy
          simp [h0]
        rcases hcond.1 with ⟨x', hx'⟩
        rcases hcond.2 with ⟨y', hy'⟩
        have hy1 : y.1 = (u' : ℤ) * x' := by
          have : 2 * y.1 = 2 * ((u' : ℤ) * x') := by push_cast at hx'; linarith
          omega
        refine ⟨(x', y'), ?_, Prod.ext hy1.symm hy'.symm⟩
        apply smoothWeight_prod_support_box Υ hX hu_pos hu_pos (x', y')
        have h1 : (((u' + u' : ℕ) : ℝ) * (x' : ℝ) / X) = 2 * (y.1 : ℝ) / X := by
          rw [hy1]; push_cast; ring
        have h2 : (((u' + u' : ℕ) : ℝ) * (y' : ℝ) / X) = (y.2 : ℝ) / X := by
          rw [hy']; push_cast; ring
        rw [h1, h2]
        exact hΥne
    rw [hLHS]
    have hRHS_eq :
        ∑ n ∈ symRes q₀, ∑ m ∈ symRes q₀,
          lambdaEff f Υ X β q (u' + u') n m * SfEff f q (u' + u') r n m =
        ∑ xy ∈ B_even,
          ((Υ (((u' + u' : ℕ) : ℝ) * (xy.1 : ℝ) / X) *
              Υ (((u' + u' : ℕ) : ℝ) * (xy.2 : ℝ) / X) : ℝ) : ℂ) *
            eChar (β * (((u' + u' : ℕ) : ℝ) ^ 2) * (f.eval xy.1 xy.2 : ℝ)) *
            ∑ n ∈ symRes q₀, ∑ m ∈ symRes q₀,
              eqChar q₀ (-(n * xy.1 + m * xy.2)) *
                ((1 / ((q₀ : ℂ) ^ 2)) *
                  ∑ k ∈ Finset.range q₀, ∑ l ∈ Finset.range q₀,
                    eqChar q₀ (r * u₀ * f.eval (k : ℤ) (l : ℤ)) *
                      eqChar q₀ (n * (k : ℤ) + m * (l : ℤ))) := by
      have hterm : ∀ n m : ℤ,
          lambdaEff f Υ X β q (u' + u') n m * SfEff f q (u' + u') r n m =
          ∑ xy ∈ B_even,
            ((Υ (((u' + u' : ℕ) : ℝ) * (xy.1 : ℝ) / X) *
                Υ (((u' + u' : ℕ) : ℝ) * (xy.2 : ℝ) / X) : ℝ) : ℂ) *
              eChar (β * (((u' + u' : ℕ) : ℝ) ^ 2) * (f.eval xy.1 xy.2 : ℝ)) *
              (eqChar q₀ (-(n * xy.1 + m * xy.2)) *
                ((1 / ((q₀ : ℂ) ^ 2)) *
                  ∑ k ∈ Finset.range q₀, ∑ l ∈ Finset.range q₀,
                    eqChar q₀ (r * u₀ * f.eval (k : ℤ) (l : ℤ)) *
                      eqChar q₀ (n * (k : ℤ) + m * (l : ℤ)))) := by
        intro n m
        have heven : Even (u' + u') := ⟨u', rfl⟩
        simp only [lambdaEff, SfEff, hnotOdd, false_and, ↓reduceIte, heven]
        rw [hlambdaF_sum n m, Finset.sum_mul]
        refine Finset.sum_congr rfl fun xy _ => ?_
        have hSf : Sec5b.Sf f q₀ (r * u₀) n m =
            (1 / ((q₀ : ℂ) ^ 2)) *
              ∑ k ∈ Finset.range q₀, ∑ l ∈ Finset.range q₀,
                eqChar q₀ (r * u₀ * f.eval (k : ℤ) (l : ℤ)) *
                  eqChar q₀ (n * (k : ℤ) + m * (l : ℤ)) := by
          unfold Sec5b.Sf
          congr 1
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
          rw [← eqChar_add]
          congr 1
          ring
        rw [hSf]
        ring
      simp_rw [hterm]
      calc ∑ n ∈ symRes q₀, ∑ m ∈ symRes q₀, ∑ xy ∈ B_even, _
          = ∑ n ∈ symRes q₀, ∑ xy ∈ B_even, ∑ m ∈ symRes q₀, _ :=
              Finset.sum_congr rfl fun n _ => Finset.sum_comm
        _ = ∑ xy ∈ B_even, ∑ n ∈ symRes q₀, ∑ m ∈ symRes q₀, _ := Finset.sum_comm
        _ = _ := by
              refine Finset.sum_congr rfl fun xy _ => ?_
              simp_rw [← Finset.mul_sum]
    rw [hRHS_eq]
    refine Finset.sum_congr rfl fun xy _ => ?_
    congr 1
    symm
    refine fourier_inversion_2d hq₀ (fun k l => eqChar q₀ (r * u₀ * f.eval k l)) ?_ xy.1 xy.2
    intro k k' l l' hk hl
    exact eqChar_congr hq₀ ((Int.ModEq.refl (r * u₀)).mul (bqf_eval_modEq f hk hl))
  · -- Odd u
    have hodd_u : Odd u := Nat.not_even_iff_odd.mp he
    have hcop_u2 : Nat.Coprime u 2 := Nat.coprime_two_right.mpr hodd_u
    have hLHS_odd : Rfu_hat f Υ X u ((r : ℝ) / (q : ℝ) + β) =
        ∑ xy ∈ B_odd,
          ((Υ (2 * (u : ℝ) * (xy.1 : ℝ) / X) * Υ ((u : ℝ) * (xy.2 : ℝ) / X) : ℝ) : ℂ) *
            eChar (β * ((u : ℝ) ^ 2) * (f.eval (2 * xy.1) xy.2 : ℝ)) *
            eqChar q₀ (r * u₀ * f.eval (2 * xy.1) xy.2) := by
      unfold Rfu_hat
      let φ : ℤ × ℤ → ℤ × ℤ := fun xy => ((u : ℤ) * xy.1, (u : ℤ) * xy.2)
      have hφ_inj : Function.Injective φ := by
        intro a b h
        have h1 : (u : ℤ) * a.1 = (u : ℤ) * b.1 := congrArg Prod.fst h
        have h2 : (u : ℤ) * a.2 = (u : ℤ) * b.2 := congrArg Prod.snd h
        exact Prod.ext (mul_left_cancel₀ (by omega) h1) (mul_left_cancel₀ (by omega) h2)
      rw [finsum_eq_sum_reindex _ φ hφ_inj B_odd]
      · refine Finset.sum_congr rfl fun xy _ => ?_
        have hdvd1 : (u : ℤ) ∣ 2 * ((u : ℤ) * xy.1) := ⟨2 * xy.1, by ring⟩
        have hdvd2 : (u : ℤ) ∣ (u : ℤ) * xy.2 := dvd_mul_right _ _
        simp only [φ, hdvd1, hdvd2, and_self, ↓reduceIte]
        have hx_eq : 2 * ((u : ℤ) * xy.1) = (u : ℤ) * (2 * xy.1) := by ring
        have hx_eq_r : 2 * (((u : ℤ) * xy.1 : ℤ) : ℝ) / X =
            2 * (u : ℝ) * (xy.1 : ℝ) / X := by push_cast; ring
        have hy_eq_r : (((u : ℤ) * xy.2 : ℤ) : ℝ) / X =
            (u : ℝ) * (xy.2 : ℝ) / X := by push_cast; ring
        rw [hx_eq, hx_eq_r, hy_eq_r, bqf_eval_mul]
        have hphase :
            eChar (((r : ℝ) / (q : ℝ) + β) *
              (((u : ℤ) ^ 2 * f.eval (2 * xy.1) xy.2 : ℤ) : ℝ)) =
            eChar (β * ((u : ℝ) ^ 2) * (f.eval (2 * xy.1) xy.2 : ℝ)) *
              eqChar q₀ (r * u₀ * f.eval (2 * xy.1) xy.2) := by
          have harg : ((r : ℝ) / (q : ℝ) + β) *
                (((u : ℤ) ^ 2 * f.eval (2 * xy.1) xy.2 : ℤ) : ℝ) =
              (β * ((u : ℝ) ^ 2) * (f.eval (2 * xy.1) xy.2 : ℝ)) +
                ((r : ℝ) / (q : ℝ)) * (((u : ℝ) ^ 2) * (f.eval (2 * xy.1) xy.2 : ℝ)) := by
            push_cast; ring
          rw [harg, eChar_add, eChar_r_div_q_mul_u_sq hq r (f.eval (2 * xy.1) xy.2)]
        rw [hphase]
        ring
      · intro y hy
        have hcond : (u : ℤ) ∣ (2 * y.1) ∧ (u : ℤ) ∣ y.2 := by
          by_contra hc
          apply hy
          simp only [hc, ↓reduceIte]
        have hΥne : Υ (2 * (y.1 : ℝ) / X) * Υ ((y.2 : ℝ) / X) ≠ 0 := by
          intro h0; apply hy; simp [h0]
        have hu_dvd_y1 : (u : ℤ) ∣ y.1 := by
          have h1 : u ∣ (2 * y.1).natAbs := Int.natCast_dvd.mp hcond.1
          rw [Int.natAbs_mul, show (2 : ℤ).natAbs = 2 from rfl] at h1
          exact Int.natCast_dvd.mpr (hcop_u2.dvd_of_dvd_mul_left h1)
        rcases hu_dvd_y1 with ⟨x', hx'⟩
        rcases hcond.2 with ⟨y', hy'⟩
        refine ⟨(x', y'), ?_, Prod.ext hx'.symm hy'.symm⟩
        apply smoothWeight_prod_support_box Υ hX h2u_pos hu_pos (x', y')
        have h1 : 2 * (u : ℝ) * (x' : ℝ) / X = 2 * (y.1 : ℝ) / X := by
          rw [hx']; push_cast; ring
        have h2 : (u : ℝ) * (y' : ℝ) / X = (y.2 : ℝ) / X := by
          rw [hy']; push_cast; ring
        rw [h1, h2]
        exact hΥne
    by_cases ho : Odd q₀
    · -- Case 2: Odd u and Odd q₀
      rw [hLHS_odd]
      have hSf_odd : ∀ n m : ℤ,
          SfEff f q u r n m =
          (1 / ((q₀ : ℂ) ^ 2)) *
            ∑ k ∈ Finset.range q₀, ∑ l ∈ Finset.range q₀,
              eqChar q₀ (r * u₀ * f.eval (2 * (k : ℤ)) (l : ℤ)) *
                eqChar q₀ (n * (k : ℤ) + m * (l : ℤ)) := by
        intro n m
        simp only [SfEff, ← hq₀_def, ← hu₀_def, he, ho, ↓reduceIte, Sec5b.Sf]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        have hl_eq :
            ∑ l ∈ Finset.range q₀,
              eqChar q₀ (r * (4 * u₀) * f.eval (k : ℤ) (l : ℤ) + n * (k : ℤ) + 2 * m * (l : ℤ)) =
            ∑ l ∈ Finset.range q₀,
              eqChar q₀ (r * u₀ * f.eval (2 * (k : ℤ)) (2 * (l : ℤ)) +
                n * (k : ℤ) + m * (2 * (l : ℤ))) := by
          refine Finset.sum_congr rfl fun l _ => ?_
          congr 1
          rw [bqf_eval_mul]
          ring
        rw [hl_eq]
        have hreindex := sum_range_two_mul hq₀ ho
          (fun w => eqChar q₀ (r * u₀ * f.eval (2 * (k : ℤ)) w + n * (k : ℤ) + m * w))
          (fun a b hab => eqChar_congr hq₀
            ((((Int.ModEq.refl (r * u₀)).mul
              (bqf_eval_modEq f (Int.ModEq.refl _) hab)).add (Int.ModEq.refl _)).add
              ((Int.ModEq.refl m).mul hab)))
        rw [hreindex]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← eqChar_add]
        congr 1
        ring
      have hRHS_eq :
          ∑ n ∈ symRes q₀, ∑ m ∈ symRes q₀,
            lambdaEff f Υ X β q u n m * SfEff f q u r n m =
          ∑ xy ∈ B_odd,
            ((Υ (2 * (u : ℝ) * (xy.1 : ℝ) / X) * Υ ((u : ℝ) * (xy.2 : ℝ) / X) : ℝ) : ℂ) *
              eChar (β * ((u : ℝ) ^ 2) * (f.eval (2 * xy.1) xy.2 : ℝ)) *
              ∑ n ∈ symRes q₀, ∑ m ∈ symRes q₀,
                eqChar q₀ (-(n * xy.1 + m * xy.2)) *
                  ((1 / ((q₀ : ℂ) ^ 2)) *
                    ∑ k ∈ Finset.range q₀, ∑ l ∈ Finset.range q₀,
                      eqChar q₀ (r * u₀ * f.eval (2 * (k : ℤ)) (l : ℤ)) *
                        eqChar q₀ (n * (k : ℤ) + m * (l : ℤ))) := by
        have hterm : ∀ n m : ℤ,
            lambdaEff f Υ X β q u n m * SfEff f q u r n m =
            ∑ xy ∈ B_odd,
              ((Υ (2 * (u : ℝ) * (xy.1 : ℝ) / X) * Υ ((u : ℝ) * (xy.2 : ℝ) / X) : ℝ) : ℂ) *
                eChar (β * ((u : ℝ) ^ 2) * (f.eval (2 * xy.1) xy.2 : ℝ)) *
                (eqChar q₀ (-(n * xy.1 + m * xy.2)) *
                  ((1 / ((q₀ : ℂ) ^ 2)) *
                    ∑ k ∈ Finset.range q₀, ∑ l ∈ Finset.range q₀,
                      eqChar q₀ (r * u₀ * f.eval (2 * (k : ℤ)) (l : ℤ)) *
                        eqChar q₀ (n * (k : ℤ) + m * (l : ℤ)))) := by
          intro n m
          simp only [lambdaEff, ← hq₀_def, hodd_u, ho, and_self, ↓reduceIte]
          rw [hlambdaFOdd_sum n m, hSf_odd n m, Finset.sum_mul]
          refine Finset.sum_congr rfl fun xy _ => by ring
        simp_rw [hterm]
        calc ∑ n ∈ symRes q₀, ∑ m ∈ symRes q₀, ∑ xy ∈ B_odd, _
            = ∑ n ∈ symRes q₀, ∑ xy ∈ B_odd, ∑ m ∈ symRes q₀, _ :=
                Finset.sum_congr rfl fun n _ => Finset.sum_comm
          _ = ∑ xy ∈ B_odd, ∑ n ∈ symRes q₀, ∑ m ∈ symRes q₀, _ := Finset.sum_comm
          _ = _ := by
                refine Finset.sum_congr rfl fun xy _ => ?_
                simp_rw [← Finset.mul_sum]
      rw [hRHS_eq]
      refine Finset.sum_congr rfl fun xy _ => ?_
      congr 1
      symm
      refine fourier_inversion_2d hq₀ (fun k l => eqChar q₀ (r * u₀ * f.eval (2 * k) l)) ?_ xy.1 xy.2
      intro k k' l l' hk hl
      exact eqChar_congr hq₀
        ((Int.ModEq.refl (r * u₀)).mul (bqf_eval_modEq f ((Int.ModEq.refl 2).mul hk) hl))
    · -- Case 3: Odd u and Even q₀
      have heven_q₀ : Even q₀ := Nat.not_odd_iff_even.mp ho
      have hSf_even : ∀ n m : ℤ,
          SfEff f q u r n m =
          (1 / ((q₀ : ℂ) ^ 2)) *
            ∑ k ∈ Finset.range q₀, ∑ l ∈ Finset.range q₀,
              (if (2 : ℤ) ∣ (k : ℤ) then eqChar q₀ (r * u₀ * f.eval (k : ℤ) (l : ℤ)) else 0) *
                eqChar q₀ (n * (k : ℤ) + m * (l : ℤ)) := by
        intro n m
        simp only [SfEff, ← hq₀_def, ← hu₀_def, he, ho, ↓reduceIte, Sec5b.Sf]
        rw [← mul_add, ← mul_assoc, mul_comm ((1 : ℂ) / 2), mul_assoc]
        congr 1
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        have hshift :
            eqChar q₀ (r * u₀ * f.eval (k : ℤ) (l : ℤ) +
                (n + ((q₀ / 2 : ℕ) : ℤ)) * (k : ℤ) + m * (l : ℤ)) =
            eqChar q₀ (r * u₀ * f.eval (k : ℤ) (l : ℤ) + n * (k : ℤ) + m * (l : ℤ)) *
              eqChar q₀ (((q₀ / 2 : ℕ) : ℤ) * (k : ℤ)) := by
          rw [← eqChar_add]
          congr 1
          ring
        rw [hshift]
        have hcomb :
            ((1 : ℂ) / 2) *
              (eqChar q₀ (r * u₀ * f.eval (k : ℤ) (l : ℤ) + n * (k : ℤ) + m * (l : ℤ)) +
                eqChar q₀ (r * u₀ * f.eval (k : ℤ) (l : ℤ) + n * (k : ℤ) + m * (l : ℤ)) *
                  eqChar q₀ (((q₀ / 2 : ℕ) : ℤ) * (k : ℤ))) =
            (((1 : ℂ) / 2) * (1 + eqChar q₀ (((q₀ / 2 : ℕ) : ℤ) * (k : ℤ)))) *
              (eqChar q₀ (r * u₀ * f.eval (k : ℤ) (l : ℤ)) *
                eqChar q₀ (n * (k : ℤ) + m * (l : ℤ))) := by
          rw [← eqChar_add q₀ (r * u₀ * f.eval (k : ℤ) (l : ℤ)) (n * (k : ℤ) + m * (l : ℤ))]
          have : r * u₀ * f.eval (k : ℤ) (l : ℤ) + (n * (k : ℤ) + m * (l : ℤ)) =
              r * u₀ * f.eval (k : ℤ) (l : ℤ) + n * (k : ℤ) + m * (l : ℤ) := by ring
          rw [this]
          ring
        rw [hcomb, eqChar_half_even hq₀ heven_q₀ (k : ℤ)]
        split_ifs <;> simp
      have hRHS_eq :
          ∑ n ∈ symRes q₀, ∑ m ∈ symRes q₀,
            lambdaEff f Υ X β q u n m * SfEff f q u r n m =
          ∑ xy ∈ B_even,
            ((Υ ((u : ℝ) * (xy.1 : ℝ) / X) * Υ ((u : ℝ) * (xy.2 : ℝ) / X) : ℝ) : ℂ) *
              eChar (β * ((u : ℝ) ^ 2) * (f.eval xy.1 xy.2 : ℝ)) *
              (if (2 : ℤ) ∣ xy.1 then eqChar q₀ (r * u₀ * f.eval xy.1 xy.2) else 0) := by
        have hswap :
            ∑ n ∈ symRes q₀, ∑ m ∈ symRes q₀,
              lambdaEff f Υ X β q u n m * SfEff f q u r n m =
            ∑ xy ∈ B_even,
              ((Υ ((u : ℝ) * (xy.1 : ℝ) / X) * Υ ((u : ℝ) * (xy.2 : ℝ) / X) : ℝ) : ℂ) *
                eChar (β * ((u : ℝ) ^ 2) * (f.eval xy.1 xy.2 : ℝ)) *
                ∑ n ∈ symRes q₀, ∑ m ∈ symRes q₀,
                  eqChar q₀ (-(n * xy.1 + m * xy.2)) *
                    ((1 / ((q₀ : ℂ) ^ 2)) *
                      ∑ k ∈ Finset.range q₀, ∑ l ∈ Finset.range q₀,
                        (if (2 : ℤ) ∣ (k : ℤ) then
                          eqChar q₀ (r * u₀ * f.eval (k : ℤ) (l : ℤ)) else 0) *
                          eqChar q₀ (n * (k : ℤ) + m * (l : ℤ))) := by
          have hterm : ∀ n m : ℤ,
              lambdaEff f Υ X β q u n m * SfEff f q u r n m =
              ∑ xy ∈ B_even,
                ((Υ ((u : ℝ) * (xy.1 : ℝ) / X) * Υ ((u : ℝ) * (xy.2 : ℝ) / X) : ℝ) : ℂ) *
                  eChar (β * ((u : ℝ) ^ 2) * (f.eval xy.1 xy.2 : ℝ)) *
                  (eqChar q₀ (-(n * xy.1 + m * xy.2)) *
                    ((1 / ((q₀ : ℂ) ^ 2)) *
                      ∑ k ∈ Finset.range q₀, ∑ l ∈ Finset.range q₀,
                        (if (2 : ℤ) ∣ (k : ℤ) then
                          eqChar q₀ (r * u₀ * f.eval (k : ℤ) (l : ℤ)) else 0) *
                          eqChar q₀ (n * (k : ℤ) + m * (l : ℤ)))) := by
            intro n m
            simp only [lambdaEff, ← hq₀_def, ho, and_false, ↓reduceIte]
            rw [hlambdaF_sum n m, hSf_even n m, Finset.sum_mul]
            refine Finset.sum_congr rfl fun xy _ => by ring
          simp_rw [hterm]
          calc ∑ n ∈ symRes q₀, ∑ m ∈ symRes q₀, ∑ xy ∈ B_even, _
              = ∑ n ∈ symRes q₀, ∑ xy ∈ B_even, ∑ m ∈ symRes q₀, _ :=
                  Finset.sum_congr rfl fun n _ => Finset.sum_comm
            _ = ∑ xy ∈ B_even, ∑ n ∈ symRes q₀, ∑ m ∈ symRes q₀, _ := Finset.sum_comm
            _ = _ := by
                  refine Finset.sum_congr rfl fun xy _ => ?_
                  simp_rw [← Finset.mul_sum]
        rw [hswap]
        refine Finset.sum_congr rfl fun xy _ => ?_
        congr 1
        refine fourier_inversion_2d hq₀
          (fun k l => if (2 : ℤ) ∣ k then eqChar q₀ (r * u₀ * f.eval k l) else 0) ?_ xy.1 xy.2
        intro k k' l l' hk hl
        have h2q₀ : (2 : ℤ) ∣ (q₀ : ℤ) := by
          rcases heven_q₀ with ⟨t, ht⟩
          exact ⟨(t : ℤ), by omega⟩
        have h2iff : (2 : ℤ) ∣ k ↔ (2 : ℤ) ∣ k' := by
          have hd : (2 : ℤ) ∣ (k' - k) := dvd_trans h2q₀ (Int.modEq_iff_dvd.mp hk)
          constructor
          · intro h2k
            have : k' = k + (k' - k) := by ring
            rw [this]
            exact dvd_add h2k hd
          · intro h2k'
            have : k = k' - (k' - k) := by ring
            rw [this]
            exact dvd_sub h2k' hd
        by_cases h2k : (2 : ℤ) ∣ k
        · have h2k' : (2 : ℤ) ∣ k' := h2iff.mp h2k
          simp only [h2k, h2k', ↓reduceIte]
          exact eqChar_congr hq₀ ((Int.ModEq.refl (r * u₀)).mul (bqf_eval_modEq f hk hl))
        · have h2k' : ¬ (2 : ℤ) ∣ k' := fun h => h2k (h2iff.mpr h)
          simp only [h2k, h2k', ↓reduceIte]
      rw [hLHS_odd, hRHS_eq]
      symm
      calc ∑ xy ∈ B_even,
              ((Υ ((u : ℝ) * (xy.1 : ℝ) / X) * Υ ((u : ℝ) * (xy.2 : ℝ) / X) : ℝ) : ℂ) *
                eChar (β * ((u : ℝ) ^ 2) * (f.eval xy.1 xy.2 : ℝ)) *
                (if (2 : ℤ) ∣ xy.1 then eqChar q₀ (r * u₀ * f.eval xy.1 xy.2) else 0)
          = ∑ᶠ xy : ℤ × ℤ,
              ((Υ ((u : ℝ) * (xy.1 : ℝ) / X) * Υ ((u : ℝ) * (xy.2 : ℝ) / X) : ℝ) : ℂ) *
                eChar (β * ((u : ℝ) ^ 2) * (f.eval xy.1 xy.2 : ℝ)) *
                (if (2 : ℤ) ∣ xy.1 then eqChar q₀ (r * u₀ * f.eval xy.1 xy.2) else 0) := by
              symm
              refine finsum_eq_sum_of_support_subset _ fun xy hxy => ?_
              rw [Function.mem_support] at hxy
              have hne : Υ ((u : ℝ) * (xy.1 : ℝ) / X) * Υ ((u : ℝ) * (xy.2 : ℝ) / X) ≠ 0 := by
                intro h0; apply hxy; simp [h0]
              exact smoothWeight_prod_support_box Υ hX hu_pos hu_pos xy hne
        _ = ∑ xy ∈ B_odd,
              ((Υ (2 * (u : ℝ) * (xy.1 : ℝ) / X) * Υ ((u : ℝ) * (xy.2 : ℝ) / X) : ℝ) : ℂ) *
                eChar (β * ((u : ℝ) ^ 2) * (f.eval (2 * xy.1) xy.2 : ℝ)) *
                eqChar q₀ (r * u₀ * f.eval (2 * xy.1) xy.2) := by
              let ψ : ℤ × ℤ → ℤ × ℤ := fun xy => (2 * xy.1, xy.2)
              have hψ_inj : Function.Injective ψ := by
                intro a b h
                have h1 : 2 * a.1 = 2 * b.1 := congrArg Prod.fst h
                have h2 : (ψ a).2 = (ψ b).2 := congrArg Prod.snd h
                exact Prod.ext (by omega) h2
              rw [finsum_eq_sum_reindex _ ψ hψ_inj B_odd]
              · refine Finset.sum_congr rfl fun xy _ => ?_
                have h2d : (2 : ℤ) ∣ (2 * xy.1) := dvd_mul_right 2 xy.1
                simp only [ψ, h2d, ↓reduceIte]
                have hx_r : (u : ℝ) * ((2 * xy.1 : ℤ) : ℝ) / X =
                    2 * (u : ℝ) * (xy.1 : ℝ) / X := by push_cast; ring
                rw [hx_r]
              · intro y hy
                have h2d : (2 : ℤ) ∣ y.1 := by
                  by_contra hc
                  apply hy
                  simp [hc]
                have hΥne : Υ ((u : ℝ) * (y.1 : ℝ) / X) * Υ ((u : ℝ) * (y.2 : ℝ) / X) ≠ 0 := by
                  intro h0; apply hy; simp [h0]
                rcases h2d with ⟨x₁, hx₁⟩
                refine ⟨(x₁, y.2), ?_, Prod.ext hx₁.symm rfl⟩
                apply smoothWeight_prod_support_box Υ hX h2u_pos hu_pos (x₁, y.2)
                have h1 : 2 * (u : ℝ) * (x₁ : ℝ) / X = (u : ℝ) * (y.1 : ℝ) / X := by
                  rw [hx₁]; push_cast; ring
                rw [h1]
                exact hΥne

/-- Paper: §9, eq. (9.2), p. 48 (verbatim even-$u$ specialization with symmetric residues).
For even $u \ge 1$, `completion_eq` reduces directly to eq. (9.2) with `lambdaF` and `Sec5b.Sf`. -/
theorem completion_eq_even (f : Sec5b.BinaryQuadForm) (Υ : Sec3.SmoothWeight)
    {X : ℝ} (hX : 0 < X) (β : ℝ) (q u : ℕ) (hq : 1 ≤ q) (hu : 1 ≤ u)
    (heven : Even u) (r : ℤ) :
    Rfu_hat f Υ X u ((r : ℝ) / (q : ℝ) + β) =
      ∑ n ∈ symRes (q0Val q u), ∑ m ∈ symRes (q0Val q u),
        lambdaF f Υ X β ((n : ℝ) / (q0Val q u : ℝ)) ((m : ℝ) / (q0Val q u : ℝ)) u *
          Sec5b.Sf f (q0Val q u) (r * (u0Val q u : ℤ)) n m := by
  have hnotOdd : ¬ Odd u := Nat.not_odd_iff_even.mpr heven
  simpa [lambdaEff, SfEff, heven, hnotOdd] using completion_eq f Υ hX β q u hq hu r

/-! ### 4. Post-Cauchy–Schwarz pair sums and decompositions (eqs. 9.4, 9.5, 9.9) -/

/-- Paper: §9, eq. (9.4), p. 48.
The Archimedean $\beta$-integral
$$\int_{|\beta| < 1/(q M)} \lambda_{\mathrm{eff}}(f, X, \beta; q, u, n, m)
\overline{\lambda_{\mathrm{eff}}(f', X, \beta; q, u, n', m')}\, e(\beta(a' - a))\,d\beta.$$
Deviation: (9.4) prints e(β(a - a')). Conjugating the primed factor in (9.3) gives e(β(a' - a)), as in the modular factor (see E-903). -/
@[expose] noncomputable def archIntegral (Υ : Sec3.SmoothWeight) (N : ℝ) (q u : ℕ)
    (frakF frakF' : Sec5b.ShiftedQuadForm) (n m n' m' : ℤ) : ℂ :=
  ∫ β in {β : ℝ | |β| < 1 / ((q : ℝ) * Sec3.paramM N)},
    lambdaEff frakF.form Υ (Sec3.paramX N) β q u n m *
      starRingEnd ℂ (lambdaEff frakF'.form Υ (Sec3.paramX N) β q u n' m') *
      eChar (β * ((frakF'.shift - frakF.shift : ℤ) : ℝ))

open scoped Classical in
/-- Paper: §9, eq. (9.4), p. 48.
Deviation: E-901. Filtered complex pair sum after Cauchy–Schwarz in $u$ and completion (9.2)
over symmetric residues `symRes q₀`, parametrized by an arbitrary selection predicate `Pred`
on `(u, q, p, p', n, m, n', m')`. -/
@[expose] noncomputable def IQSum (v : Fin 4 → ℤ) (Υ : Sec3.SmoothWeight)
    (P : Sec3.CircleParams) (N Q : ℝ)
    (Pred : ℕ → ℕ → (Gamma × Gamma) → (Gamma × Gamma) → ℤ → ℤ → ℤ → ℤ → Prop) : ℂ :=
  ∑ u ∈ Finset.Ico 1 ⌈P.U N⌉₊,
    ∑ q ∈ Finset.Ico ⌈Q⌉₊ ⌈2 * Q⌉₊,
      ∑ p ∈ Sec3.familyPairs v P N, ∑ p' ∈ Sec3.familyPairs v P N,
        ∑ n ∈ symRes (q0Val q u), ∑ m ∈ symRes (q0Val q u),
          ∑ n' ∈ symRes (q0Val q u), ∑ m' ∈ symRes (q0Val q u),
            if Pred u q p p' n m n' m' then
              SsumEff q u (Sec5b.tag v p) (Sec5b.tag v p') n m n' m' *
                archIntegral Υ N q u (Sec5b.tag v p) (Sec5b.tag v p') n m n' m'
            else 0

/-- Paper: §9, eqs. (9.4)–(9.6), (9.9), pp. 48–50.
Nonnegative filtered minor-arc contribution `U * ‖IQSum v Υ P N Q Pred‖`.
Deviation: E-904. Defining filtered pieces via the real norm `U * ‖IQSum ...‖` yields triangle
inequalities for partitions (`IQ_le_IQEq_add_IQNe`, `IQEq_le_IQEqEq_add_IQEqNe`), while exact
additivity holds for the unnormed complex sum (`IQSum_diag_eq_add`) and for the nonnegative
majorant of eq. (9.6) (`lemma9_1RHS_diag_eq_add` in `Apollonian.Sec9b`). -/
@[expose] noncomputable def IQPart (v : Fin 4 → ℤ) (Υ : Sec3.SmoothWeight)
    (P : Sec3.CircleParams) (N Q : ℝ)
    (Pred : ℕ → ℕ → (Gamma × Gamma) → (Gamma × Gamma) → ℤ → ℤ → ℤ → ℤ → Prop) : ℝ :=
  P.U N * ‖IQSum v Υ P N Q Pred‖

/-- Paper: §9, eq. (9.5), p. 48. Diagonal predicate $a' = a$. -/
@[expose] def diagPred (v : Fin 4 → ℤ) :
    ℕ → ℕ → (Gamma × Gamma) → (Gamma × Gamma) → ℤ → ℤ → ℤ → ℤ → Prop :=
  fun _ _ p p' _ _ _ _ => (Sec5b.tag v p').shift = (Sec5b.tag v p).shift

/-- Paper: §9, eq. (9.5), p. 48. Off-diagonal predicate $a' \neq a$. -/
@[expose] def offDiagPred (v : Fin 4 → ℤ) :
    ℕ → ℕ → (Gamma × Gamma) → (Gamma × Gamma) → ℤ → ℤ → ℤ → ℤ → Prop :=
  fun _ _ p p' _ _ _ _ => (Sec5b.tag v p').shift ≠ (Sec5b.tag v p).shift

/-- Paper: §9, eq. (9.9), p. 50.
Deviation: E-901. Diagonal matching-dual predicate $a' = a$ and
$f(m_{\mathrm{eff}}, -n) = f'(m'_{\mathrm{eff}}, -n')$ (equivalent to
$\mathfrak{f}(m_{\mathrm{eff}}, -n) = \mathfrak{f}'(m'_{\mathrm{eff}}, -n')$ since $a' = a$). -/
@[expose] def dualEqPred (v : Fin 4 → ℤ) :
    ℕ → ℕ → (Gamma × Gamma) → (Gamma × Gamma) → ℤ → ℤ → ℤ → ℤ → Prop :=
  fun u q p p' n m n' m' =>
    (Sec5b.tag v p').shift = (Sec5b.tag v p).shift ∧
      (Sec5b.tag v p).form.eval (effM u (q0Val q u) m) (-n) =
        (Sec5b.tag v p').form.eval (effM u (q0Val q u) m') (-n')

/-- Paper: §9, eq. (9.9), p. 50.
Deviation: E-901. Diagonal distinct-dual predicate $a' = a$ and
$f(m_{\mathrm{eff}}, -n) \neq f'(m'_{\mathrm{eff}}, -n')$. -/
@[expose] def dualNePred (v : Fin 4 → ℤ) :
    ℕ → ℕ → (Gamma × Gamma) → (Gamma × Gamma) → ℤ → ℤ → ℤ → ℤ → Prop :=
  fun u q p p' n m n' m' =>
    (Sec5b.tag v p').shift = (Sec5b.tag v p).shift ∧
      (Sec5b.tag v p).form.eval (effM u (q0Val q u) m) (-n) ≠
        (Sec5b.tag v p').form.eval (effM u (q0Val q u) m') (-n')

/-- Paper: §9, eq. (9.5), p. 48. The diagonal minor-arc contribution $\mathcal{I}_Q^{(=)}$.
Deviation: E-904. Real-norm convention `IQPart v Υ P N Q (diagPred v) = U * ‖IQSum ...‖`
(exact additivity in (9.9) holds on `IQSum` and on the nonnegative majorant `lemma9_1RHS`). -/
@[expose] noncomputable def IQEq (v : Fin 4 → ℤ) (Υ : Sec3.SmoothWeight)
    (P : Sec3.CircleParams) (N Q : ℝ) : ℝ :=
  IQPart v Υ P N Q (diagPred v)

/-- Paper: §9, eq. (9.5), p. 48. The off-diagonal minor-arc contribution $\mathcal{I}_Q^{(\neq)}$.
Deviation: E-904. Real-norm convention `IQPart v Υ P N Q (offDiagPred v) = U * ‖IQSum ...‖`. -/
@[expose] noncomputable def IQNe (v : Fin 4 → ℤ) (Υ : Sec3.SmoothWeight)
    (P : Sec3.CircleParams) (N Q : ℝ) : ℝ :=
  IQPart v Υ P N Q (offDiagPred v)

/-- Paper: §9, eq. (9.9), p. 50.
The diagonal matching-dual contribution $\mathcal{I}_Q^{(=, =)}$.
Deviation: E-904. Real-norm convention `IQPart v Υ P N Q (dualEqPred v) = U * ‖IQSum ...‖`
(cf. `IQSum_diag_eq_add` and `lemma9_1RHS_diag_eq_add`). -/
@[expose] noncomputable def IQEqEq (v : Fin 4 → ℤ) (Υ : Sec3.SmoothWeight)
    (P : Sec3.CircleParams) (N Q : ℝ) : ℝ :=
  IQPart v Υ P N Q (dualEqPred v)

/-- Paper: §9, eq. (9.9), p. 50.
The diagonal distinct-dual contribution $\mathcal{I}_Q^{(=, \neq)}$.
Deviation: E-904. Real-norm convention `IQPart v Υ P N Q (dualNePred v) = U * ‖IQSum ...‖`
(cf. `IQSum_diag_eq_add` and `lemma9_1RHS_diag_eq_add`). -/
@[expose] noncomputable def IQEqNe (v : Fin 4 → ℤ) (Υ : Sec3.SmoothWeight)
    (P : Sec3.CircleParams) (N Q : ℝ) : ℝ :=
  IQPart v Υ P N Q (dualNePred v)

/-- Paper: §9, eq. (9.3), p. 48.
Pointwise Cauchy–Schwarz in $u$ applied to `RNU_hat_eq_sum_Rfu_hat` and `completion_eq`, retaining
the even/odd $u$ parity correction (`E-901`). -/
theorem cauchy_9_3 (v : Fin 4 → ℤ) (Υ : Sec3.SmoothWeight)
    (P : Sec3.CircleParams) {N : ℝ} (hN : 0 < N)
    (q r : ℕ) (hq : 1 ≤ q) (hr : Nat.Coprime r q) (β : ℝ) :
    ‖Sec3.RNU_hat v Υ P N ((r : ℝ) / q + β)‖ ^ 2 ≤
      P.U N * ∑ u ∈ Finset.Ico 1 ⌈P.U N⌉₊,
        ‖∑ p ∈ Sec3.familyPairs v P N,
          let F := Sec5b.tag v p
          eqChar q (-(r : ℤ) * F.shift) * eChar (-(F.shift : ℝ) * β) *
            (∑ n ∈ symRes (q0Val q u), ∑ m ∈ symRes (q0Val q u),
              lambdaEff F.form Υ (Sec3.paramX N) β q u n m *
              SfEff F.form q u (r : ℤ) n m)‖ ^ 2 := by
  have _ := hr
  have hX : 0 < Sec3.paramX N := Real.rpow_pos_of_pos hN _
  have hU : 0 ≤ P.U N := by
    unfold Sec3.CircleParams.U Sec3.CircleParams.Q₀ Sec3.paramT
    positivity
  let A : ℕ → ℂ := fun u =>
    ∑ p ∈ Sec3.familyPairs v P N,
      let F := Sec5b.tag v p
      eqChar q (-(r : ℤ) * F.shift) * eChar (-(F.shift : ℝ) * β) *
        (∑ n ∈ symRes (q0Val q u), ∑ m ∈ symRes (q0Val q u),
          lambdaEff F.form Υ (Sec3.paramX N) β q u n m *
          SfEff F.form q u (r : ℤ) n m)
  have hRNU : Sec3.RNU_hat v Υ P N ((r : ℝ) / q + β) =
      ∑ u ∈ Finset.Ico 1 ⌈P.U N⌉₊, (ArithmeticFunction.moebius u : ℂ) * A u := by
    rw [RNU_hat_eq_sum_Rfu_hat v Υ P hN ((r : ℝ) / q + β)]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hu1 : 1 ≤ u := (Finset.mem_Ico.mp hu).1
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    have hcomp := completion_eq (Sec5b.tag v p).form Υ hX β q u hq hu1 (r : ℤ)
    rw [Int.cast_natCast] at hcomp
    rw [hcomp]
    congr 1
    unfold eqChar
    rw [← eChar_add]
    congr 1
    push_cast
    ring
  have hmoeb : ∀ u : ℕ, ‖(ArithmeticFunction.moebius u : ℂ)‖ ≤ 1 := by
    intro u
    rw [show (ArithmeticFunction.moebius u : ℂ) = ((ArithmeticFunction.moebius u : ℝ) : ℂ) by
      push_cast; rfl, Complex.norm_real, Real.norm_eq_abs]
    by_cases hsf : Squarefree u
    · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]
      simp [abs_pow]
    · have h0 : ArithmeticFunction.moebius u = 0 := by
        simp [ArithmeticFunction.moebius, hsf]
      simp [h0]
  have htri : ‖∑ u ∈ Finset.Ico 1 ⌈P.U N⌉₊, (ArithmeticFunction.moebius u : ℂ) * A u‖ ≤
      ∑ u ∈ Finset.Ico 1 ⌈P.U N⌉₊, ‖A u‖ := by
    calc ‖∑ u ∈ Finset.Ico 1 ⌈P.U N⌉₊, (ArithmeticFunction.moebius u : ℂ) * A u‖
        ≤ ∑ u ∈ Finset.Ico 1 ⌈P.U N⌉₊, ‖(ArithmeticFunction.moebius u : ℂ) * A u‖ :=
          norm_sum_le _ _
      _ ≤ ∑ u ∈ Finset.Ico 1 ⌈P.U N⌉₊, ‖A u‖ := by
          refine Finset.sum_le_sum fun u _ => ?_
          rw [norm_mul]
          calc ‖(ArithmeticFunction.moebius u : ℂ)‖ * ‖A u‖
              ≤ 1 * ‖A u‖ := mul_le_mul_of_nonneg_right (hmoeb u) (norm_nonneg _)
            _ = ‖A u‖ := one_mul _
  have hcard : ((Finset.Ico 1 ⌈P.U N⌉₊).card : ℝ) ≤ P.U N := by
    rw [Nat.card_Ico]
    by_cases hc : ⌈P.U N⌉₊ = 0
    · simp [hc, hU]
    · have h1 : 1 ≤ ⌈P.U N⌉₊ := Nat.one_le_iff_ne_zero.mpr hc
      rw [Nat.cast_sub h1, Nat.cast_one]
      linarith [Nat.ceil_lt_add_one hU]
  have hcs : (∑ u ∈ Finset.Ico 1 ⌈P.U N⌉₊, ‖A u‖) ^ 2 ≤
      ((Finset.Ico 1 ⌈P.U N⌉₊).card : ℝ) * ∑ u ∈ Finset.Ico 1 ⌈P.U N⌉₊, ‖A u‖ ^ 2 := by
    set S := Finset.Ico 1 ⌈P.U N⌉₊
    have hnonneg : (0 : ℝ) ≤ ∑ i ∈ S, ∑ j ∈ S, (‖A i‖ - ‖A j‖) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexpand : ∑ i ∈ S, ∑ j ∈ S, (‖A i‖ - ‖A j‖) ^ 2 =
        2 * ((S.card : ℝ) * ∑ i ∈ S, ‖A i‖ ^ 2 - (∑ i ∈ S, ‖A i‖) ^ 2) := by
      have hterm : ∀ i j : ℕ, (‖A i‖ - ‖A j‖) ^ 2 = ‖A i‖ ^ 2 + ‖A j‖ ^ 2 - 2 * (‖A i‖ * ‖A j‖) :=
        fun _ _ => by ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    linarith
  calc ‖Sec3.RNU_hat v Υ P N ((r : ℝ) / q + β)‖ ^ 2
      = ‖∑ u ∈ Finset.Ico 1 ⌈P.U N⌉₊, (ArithmeticFunction.moebius u : ℂ) * A u‖ ^ 2 := by
          rw [hRNU]
    _ ≤ (∑ u ∈ Finset.Ico 1 ⌈P.U N⌉₊, ‖A u‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
    _ ≤ ((Finset.Ico 1 ⌈P.U N⌉₊).card : ℝ) * ∑ u ∈ Finset.Ico 1 ⌈P.U N⌉₊, ‖A u‖ ^ 2 := hcs
    _ ≤ P.U N * ∑ u ∈ Finset.Ico 1 ⌈P.U N⌉₊, ‖A u‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun _ _ => sq_nonneg _)

section UnsplitHelpers

private theorem continuous_finset_sum_complex {ι : Type} (s : Finset ι)
    (f : ι → ℝ → ℂ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem continuous_finset_sum_real {ι : Type} (s : Finset ι)
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem integrable_finset_sum_complex {ι : Type} {μ : MeasureTheory.Measure ℝ}
    (s : Finset ι) (f : ι → ℝ → ℂ) (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) μ) :
    MeasureTheory.Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact MeasureTheory.integrable_zero ℝ ℂ μ
  | insert a s ha ih =>
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem integral_finset_sum_complex {ι : Type} {μ : MeasureTheory.Measure ℝ}
    (s : Finset ι) (f : ι → ℝ → ℂ) (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [heq, Finset.sum_insert ha,
      MeasureTheory.integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_complex s f fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private theorem integrable_finset_sum_real {ι : Type} {μ : MeasureTheory.Measure ℝ}
    (s : Finset ι) (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) μ) :
    MeasureTheory.Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact MeasureTheory.integrable_zero ℝ ℝ μ
  | insert a s ha ih =>
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem integral_finset_sum_real {ι : Type} {μ : MeasureTheory.Measure ℝ}
    (s : Finset ι) (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [heq, Finset.sum_insert ha,
      MeasureTheory.integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_real s f fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private theorem continuous_eChar : Continuous eChar := by
  unfold eChar
  exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

private theorem star_eChar (x : ℝ) : starRingEnd ℂ (eChar x) = eChar (-x) := by
  unfold eChar
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring

private theorem star_eqChar (q : ℕ) (x : ℤ) : starRingEnd ℂ (eqChar q x) = eqChar q (-x) := by
  unfold eqChar
  rw [star_eChar]
  congr 1
  push_cast
  ring

private theorem continuous_lambdaF (f : Sec5b.BinaryQuadForm) (Υ : Sec3.SmoothWeight)
    {X : ℝ} (hX : 0 < X) (ξ η : ℝ) (u : ℕ) (hu : 1 ≤ u) :
    Continuous (fun β : ℝ => lambdaF f Υ X β ξ η u) := by
  have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu
  set B : Finset (ℤ × ℤ) :=
    Finset.Icc (0 : ℤ) ⌈2 * X / (u : ℝ)⌉ ×ˢ Finset.Icc (0 : ℤ) ⌈2 * X / (u : ℝ)⌉
  have heq : (fun β : ℝ => lambdaF f Υ X β ξ η u) =
      fun β : ℝ => ∑ xy ∈ B,
        ((Υ ((u : ℝ) * (xy.1 : ℝ) / X) * Υ ((u : ℝ) * (xy.2 : ℝ) / X) : ℝ) : ℂ) *
          eChar (-(ξ * (xy.1 : ℝ)) - η * (xy.2 : ℝ)) *
          eChar (β * ((u : ℝ) ^ 2) * (f.eval xy.1 xy.2 : ℝ)) := by
    funext β
    unfold lambdaF
    refine finsum_eq_sum_of_support_subset _ fun xy hxy => ?_
    rw [Function.mem_support] at hxy
    have hne : Υ ((u : ℝ) * (xy.1 : ℝ) / X) * Υ ((u : ℝ) * (xy.2 : ℝ) / X) ≠ 0 := by
      intro h0; apply hxy; simp [h0]
    exact smoothWeight_prod_support_box Υ hX hu_pos hu_pos xy hne
  rw [heq]
  refine continuous_finset_sum_complex B _ fun xy _ => ?_
  exact continuous_const.mul
    (continuous_eChar.comp ((continuous_id.mul continuous_const).mul continuous_const))

private theorem continuous_lambdaFOdd (f : Sec5b.BinaryQuadForm) (Υ : Sec3.SmoothWeight)
    {X : ℝ} (hX : 0 < X) (ξ η : ℝ) (u : ℕ) (hu : 1 ≤ u) :
    Continuous (fun β : ℝ => lambdaFOdd f Υ X β ξ η u) := by
  have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu
  have h2u_pos : (0 : ℝ) < 2 * (u : ℝ) := by positivity
  set B : Finset (ℤ × ℤ) :=
    Finset.Icc (0 : ℤ) ⌈2 * X / (2 * (u : ℝ))⌉ ×ˢ Finset.Icc (0 : ℤ) ⌈2 * X / (u : ℝ)⌉
  have heq : (fun β : ℝ => lambdaFOdd f Υ X β ξ η u) =
      fun β : ℝ => ∑ xy ∈ B,
        ((Υ (2 * (u : ℝ) * (xy.1 : ℝ) / X) * Υ ((u : ℝ) * (xy.2 : ℝ) / X) : ℝ) : ℂ) *
          eChar (-(ξ * (xy.1 : ℝ)) - η * (xy.2 : ℝ)) *
          eChar (β * ((u : ℝ) ^ 2) * (f.eval (2 * xy.1) xy.2 : ℝ)) := by
    funext β
    unfold lambdaFOdd
    refine finsum_eq_sum_of_support_subset _ fun xy hxy => ?_
    rw [Function.mem_support] at hxy
    have hne : Υ (2 * (u : ℝ) * (xy.1 : ℝ) / X) * Υ ((u : ℝ) * (xy.2 : ℝ) / X) ≠ 0 := by
      intro h0; apply hxy; simp [h0]
    exact smoothWeight_prod_support_box Υ hX h2u_pos hu_pos xy hne
  rw [heq]
  refine continuous_finset_sum_complex B _ fun xy _ => ?_
  exact continuous_const.mul
    (continuous_eChar.comp ((continuous_id.mul continuous_const).mul continuous_const))

private theorem continuous_lambdaEff (f : Sec5b.BinaryQuadForm) (Υ : Sec3.SmoothWeight)
    {X : ℝ} (hX : 0 < X) (q u : ℕ) (hu : 1 ≤ u) (n m : ℤ) :
    Continuous (fun β : ℝ => lambdaEff f Υ X β q u n m) := by
  unfold lambdaEff
  dsimp only
  by_cases h : Odd u ∧ Odd (q0Val q u)
  · simp only [h]
    exact continuous_lambdaFOdd f Υ hX _ _ u hu
  · simp only [h, ↓reduceIte]
    exact continuous_lambdaF f Υ hX _ _ u hu

private theorem continuous_RNU_hat (v : Fin 4 → ℤ) (Υ : Sec3.SmoothWeight) (P : Sec3.CircleParams)
    {N : ℝ} (hN : 0 < N) :
    Continuous (fun θ : ℝ => Sec3.RNU_hat v Υ P N θ) := by
  set X : ℝ := Sec3.paramX N
  have hX : 0 < X := Real.rpow_pos_of_pos hN _
  set B : Finset (ℤ × ℤ) :=
    Finset.Icc (0 : ℤ) ⌈2 * X / 2⌉ ×ˢ Finset.Icc (0 : ℤ) ⌈2 * X / 1⌉
  have heq : (fun θ : ℝ => Sec3.RNU_hat v Υ P N θ) =
      fun θ : ℝ => ∑ p ∈ Sec3.familyPairs v P N, ∑ xy ∈ B,
        ((Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) *
            ∑ u ∈ (Int.gcd (2 * xy.1) xy.2).divisors with ((u : ℕ) : ℝ) < P.U N,
              (ArithmeticFunction.moebius u : ℝ) : ℝ) : ℂ) *
          eChar (θ * ((Sec5b.tag v p).eval (2 * xy.1) xy.2 : ℝ)) := by
    funext θ
    unfold Sec3.RNU_hat
    refine Finset.sum_congr rfl fun p _ => ?_
    refine finsum_eq_sum_of_support_subset _ fun xy hxy => ?_
    rw [Function.mem_support] at hxy
    have hne : Υ (2 * (xy.1 : ℝ) / X) * Υ (1 * (xy.2 : ℝ) / X) ≠ 0 := by
      rw [one_mul]
      intro h0; apply hxy; dsimp only [X] at h0; simp [h0]
    exact smoothWeight_prod_support_box Υ hX (by norm_num) (by norm_num) xy hne
  rw [heq]
  refine continuous_finset_sum_complex _ _ fun p _ => continuous_finset_sum_complex B _ fun xy _ => ?_
  exact continuous_const.mul (continuous_eChar.comp (continuous_id.mul continuous_const))

private theorem integrableOn_abs_lt_real {f : ℝ → ℝ} (hf : Continuous f) (R : ℝ) :
    MeasureTheory.IntegrableOn f {β : ℝ | |β| < R} := by
  have hset : {β : ℝ | |β| < R} = Set.Ioo (-R) R := by
    ext β
    simp [abs_lt]
  rw [hset]
  exact (hf.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self

private theorem integrableOn_abs_lt_complex {f : ℝ → ℂ} (hf : Continuous f) (R : ℝ) :
    MeasureTheory.IntegrableOn f {β : ℝ | |β| < R} := by
  have hset : {β : ℝ | |β| < R} = Set.Ioo (-R) R := by
    ext β
    simp [abs_lt]
  rw [hset]
  exact (hf.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self

private theorem integral_norm_sq_expand (v : Fin 4 → ℤ) (Υ : Sec3.SmoothWeight)
    (P : Sec3.CircleParams) {N : ℝ} (hN : 0 < N) (q r u : ℕ) (hu : 1 ≤ u) :
    (∫ β in {β : ℝ | |β| < 1 / ((q : ℝ) * Sec3.paramM N)},
      ‖∑ p ∈ Sec3.familyPairs v P N,
        let F := Sec5b.tag v p
        eqChar q (-(r : ℤ) * F.shift) * eChar (-(F.shift : ℝ) * β) *
          (∑ n ∈ symRes (q0Val q u), ∑ m ∈ symRes (q0Val q u),
            lambdaEff F.form Υ (Sec3.paramX N) β q u n m *
            SfEff F.form q u (r : ℤ) n m)‖ ^ 2) =
    (∑ p ∈ Sec3.familyPairs v P N, ∑ p' ∈ Sec3.familyPairs v P N,
      ∑ n ∈ symRes (q0Val q u), ∑ m ∈ symRes (q0Val q u),
        ∑ n' ∈ symRes (q0Val q u), ∑ m' ∈ symRes (q0Val q u),
          (SfEff (Sec5b.tag v p).form q u (r : ℤ) n m *
            starRingEnd ℂ (SfEff (Sec5b.tag v p').form q u (r : ℤ) n' m') *
            eqChar q ((r : ℤ) * ((Sec5b.tag v p').shift - (Sec5b.tag v p).shift))) *
          archIntegral Υ N q u (Sec5b.tag v p) (Sec5b.tag v p') n m n' m').re := by
  have hX : 0 < Sec3.paramX N := Real.rpow_pos_of_pos hN _
  set s : Set ℝ := {β : ℝ | |β| < 1 / ((q : ℝ) * Sec3.paramM N)}
  let T : (Gamma × Gamma) → ℤ → ℤ → ℝ → ℂ := fun p n m β =>
    let F := Sec5b.tag v p
    eqChar q (-(r : ℤ) * F.shift) * eChar (-(F.shift : ℝ) * β) *
      (lambdaEff F.form Υ (Sec3.paramX N) β q u n m * SfEff F.form q u (r : ℤ) n m)
  let B : ℝ → ℂ := fun β =>
    ∑ p ∈ Sec3.familyPairs v P N,
      let F := Sec5b.tag v p
      eqChar q (-(r : ℤ) * F.shift) * eChar (-(F.shift : ℝ) * β) *
        (∑ n ∈ symRes (q0Val q u), ∑ m ∈ symRes (q0Val q u),
          lambdaEff F.form Υ (Sec3.paramX N) β q u n m *
          SfEff F.form q u (r : ℤ) n m)
  have hB_eq : ∀ β : ℝ, B β =
      ∑ p ∈ Sec3.familyPairs v P N, ∑ n ∈ symRes (q0Val q u), ∑ m ∈ symRes (q0Val q u),
        T p n m β := by
    intro β
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [T, Finset.mul_sum]
  have hT_cont : ∀ p n m, Continuous (T p n m) := by
    intro p n m
    refine (continuous_const.mul
      (continuous_eChar.comp (continuous_const.mul continuous_id))).mul ?_
    exact (continuous_lambdaEff (Sec5b.tag v p).form Υ hX q u hu n m).mul continuous_const
  have hB_cont : Continuous B := by
    have : B = fun β => ∑ p ∈ Sec3.familyPairs v P N, ∑ n ∈ symRes (q0Val q u),
        ∑ m ∈ symRes (q0Val q u), T p n m β := funext hB_eq
    rw [this]
    exact continuous_finset_sum_complex _ _ fun p _ =>
      continuous_finset_sum_complex _ _ fun n _ =>
        continuous_finset_sum_complex _ _ fun m _ => hT_cont p n m
  have hB_int : MeasureTheory.IntegrableOn (fun β => B β * starRingEnd ℂ (B β)) s :=
    integrableOn_abs_lt_complex (hB_cont.mul (Complex.continuous_conj.comp hB_cont)) _
  have hnorm_re : ∀ β : ℝ, ‖B β‖ ^ 2 = (B β * starRingEnd ℂ (B β)).re := by
    intro β
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hint_re : (∫ β in s, ‖B β‖ ^ 2) = (∫ β in s, B β * starRingEnd ℂ (B β)).re := by
    simp_rw [hnorm_re]
    exact Complex.reCLM.integral_comp_comm hB_int
  rw [hint_re]
  congr 1
  let H : (Gamma × Gamma) → (Gamma × Gamma) → ℤ → ℤ → ℤ → ℤ → ℝ → ℂ :=
    fun p p' n m n' m' β =>
      lambdaEff (Sec5b.tag v p).form Υ (Sec3.paramX N) β q u n m *
        starRingEnd ℂ (lambdaEff (Sec5b.tag v p').form Υ (Sec3.paramX N) β q u n' m') *
        eChar (β * (((Sec5b.tag v p').shift - (Sec5b.tag v p).shift : ℤ) : ℝ))
  let Cmod : (Gamma × Gamma) → (Gamma × Gamma) → ℤ → ℤ → ℤ → ℤ → ℂ :=
    fun p p' n m n' m' =>
      SfEff (Sec5b.tag v p).form q u (r : ℤ) n m *
        starRingEnd ℂ (SfEff (Sec5b.tag v p').form q u (r : ℤ) n' m') *
        eqChar q ((r : ℤ) * ((Sec5b.tag v p').shift - (Sec5b.tag v p).shift))
  have hT_mul : ∀ p p' n m n' m' β,
      T p n m β * starRingEnd ℂ (T p' n' m' β) =
        Cmod p p' n m n' m' * H p p' n m n' m' β := by
    intro p p' n m n' m' β
    simp only [T, Cmod, H, map_mul, star_eqChar, star_eChar]
    have hq_phase :
        eqChar q (-(r : ℤ) * (Sec5b.tag v p).shift) *
          eqChar q (-(-(r : ℤ) * (Sec5b.tag v p').shift)) =
        eqChar q ((r : ℤ) * ((Sec5b.tag v p').shift - (Sec5b.tag v p).shift)) := by
      rw [← eqChar_add]
      congr 1
      ring
    have hβ_phase :
        eChar (-((Sec5b.tag v p).shift : ℝ) * β) *
          eChar (-(-((Sec5b.tag v p').shift : ℝ) * β)) =
        eChar (β * (((Sec5b.tag v p').shift - (Sec5b.tag v p).shift : ℤ) : ℝ)) := by
      rw [← eChar_add]
      congr 1
      push_cast
      ring
    calc eqChar q (-(r : ℤ) * (Sec5b.tag v p).shift) * eChar (-((Sec5b.tag v p).shift : ℝ) * β) *
          (lambdaEff (Sec5b.tag v p).form Υ (Sec3.paramX N) β q u n m *
            SfEff (Sec5b.tag v p).form q u (r : ℤ) n m) *
          (eqChar q (-(-(r : ℤ) * (Sec5b.tag v p').shift)) *
            eChar (-(-((Sec5b.tag v p').shift : ℝ) * β)) *
            (starRingEnd ℂ (lambdaEff (Sec5b.tag v p').form Υ (Sec3.paramX N) β q u n' m') *
              starRingEnd ℂ (SfEff (Sec5b.tag v p').form q u (r : ℤ) n' m')))
        = (SfEff (Sec5b.tag v p).form q u (r : ℤ) n m *
            starRingEnd ℂ (SfEff (Sec5b.tag v p').form q u (r : ℤ) n' m') *
            (eqChar q (-(r : ℤ) * (Sec5b.tag v p).shift) *
              eqChar q (-(-(r : ℤ) * (Sec5b.tag v p').shift)))) *
          (lambdaEff (Sec5b.tag v p).form Υ (Sec3.paramX N) β q u n m *
            starRingEnd ℂ (lambdaEff (Sec5b.tag v p').form Υ (Sec3.paramX N) β q u n' m') *
            (eChar (-((Sec5b.tag v p).shift : ℝ) * β) *
              eChar (-(-((Sec5b.tag v p').shift : ℝ) * β)))) := by ring
      _ = _ := by rw [hq_phase, hβ_phase]
  have hprod_eq : ∀ β : ℝ, B β * starRingEnd ℂ (B β) =
      ∑ p ∈ Sec3.familyPairs v P N, ∑ p' ∈ Sec3.familyPairs v P N,
        ∑ n ∈ symRes (q0Val q u), ∑ m ∈ symRes (q0Val q u),
          ∑ n' ∈ symRes (q0Val q u), ∑ m' ∈ symRes (q0Val q u),
            Cmod p p' n m n' m' * H p p' n m n' m' β := by
    intro β
    rw [hB_eq β, map_sum]
    simp_rw [map_sum]
    calc (∑ p ∈ Sec3.familyPairs v P N, ∑ n ∈ symRes (q0Val q u), ∑ m ∈ symRes (q0Val q u),
            T p n m β) *
          (∑ p' ∈ Sec3.familyPairs v P N, ∑ n' ∈ symRes (q0Val q u), ∑ m' ∈ symRes (q0Val q u),
            starRingEnd ℂ (T p' n' m' β))
        = ∑ p ∈ Sec3.familyPairs v P N, ∑ n ∈ symRes (q0Val q u), ∑ m ∈ symRes (q0Val q u),
            ∑ p' ∈ Sec3.familyPairs v P N, ∑ n' ∈ symRes (q0Val q u), ∑ m' ∈ symRes (q0Val q u),
              T p n m β * starRingEnd ℂ (T p' n' m' β) := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]
      _ = ∑ p ∈ Sec3.familyPairs v P N, ∑ n ∈ symRes (q0Val q u),
            ∑ p' ∈ Sec3.familyPairs v P N, ∑ m ∈ symRes (q0Val q u),
              ∑ n' ∈ symRes (q0Val q u), ∑ m' ∈ symRes (q0Val q u),
                T p n m β * starRingEnd ℂ (T p' n' m' β) := by
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun n _ => Finset.sum_comm
      _ = ∑ p ∈ Sec3.familyPairs v P N, ∑ p' ∈ Sec3.familyPairs v P N,
            ∑ n ∈ symRes (q0Val q u), ∑ m ∈ symRes (q0Val q u),
              ∑ n' ∈ symRes (q0Val q u), ∑ m' ∈ symRes (q0Val q u),
                T p n m β * starRingEnd ℂ (T p' n' m' β) := by
            refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
      _ = _ := by simp_rw [hT_mul]
  have hH_cont : ∀ p p' n m n' m', Continuous (H p p' n m n' m') := by
    intro p p' n m n' m'
    refine ((continuous_lambdaEff (Sec5b.tag v p).form Υ hX q u hu n m).mul
      (Complex.continuous_conj.comp
        (continuous_lambdaEff (Sec5b.tag v p').form Υ hX q u hu n' m'))).mul ?_
    exact continuous_eChar.comp (continuous_id.mul continuous_const)
  have hterm_cont : ∀ p p' n m n' m',
      Continuous (fun β => Cmod p p' n m n' m' * H p p' n m n' m' β) :=
    fun p p' n m n' m' => continuous_const.mul (hH_cont p p' n m n' m')
  simp_rw [hprod_eq]
  rw [integral_finset_sum_complex _ _ (fun p _ => integrableOn_abs_lt_complex
    (continuous_finset_sum_complex _ _ fun p' _ => continuous_finset_sum_complex _ _ fun n _ =>
      continuous_finset_sum_complex _ _ fun m _ => continuous_finset_sum_complex _ _ fun n' _ =>
        continuous_finset_sum_complex _ _ fun m' _ => hterm_cont p p' n m n' m') _)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_finset_sum_complex _ _ (fun p' _ => integrableOn_abs_lt_complex
    (continuous_finset_sum_complex _ _ fun n _ => continuous_finset_sum_complex _ _ fun m _ =>
      continuous_finset_sum_complex _ _ fun n' _ => continuous_finset_sum_complex _ _ fun m' _ =>
        hterm_cont p p' n m n' m') _)]
  refine Finset.sum_congr rfl fun p' _ => ?_
  rw [integral_finset_sum_complex _ _ (fun n _ => integrableOn_abs_lt_complex
    (continuous_finset_sum_complex _ _ fun m _ => continuous_finset_sum_complex _ _ fun n' _ =>
      continuous_finset_sum_complex _ _ fun m' _ => hterm_cont p p' n m n' m') _)]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [integral_finset_sum_complex _ _ (fun m _ => integrableOn_abs_lt_complex
    (continuous_finset_sum_complex _ _ fun n' _ => continuous_finset_sum_complex _ _ fun m' _ =>
      hterm_cont p p' n m n' m') _)]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [integral_finset_sum_complex _ _ (fun n' _ => integrableOn_abs_lt_complex
    (continuous_finset_sum_complex _ _ fun m' _ => hterm_cont p p' n m n' m') _)]
  refine Finset.sum_congr rfl fun n' _ => ?_
  rw [integral_finset_sum_complex _ _ (fun m' _ => integrableOn_abs_lt_complex
    (hterm_cont p p' n m n' m') _)]
  refine Finset.sum_congr rfl fun m' _ => ?_
  rw [MeasureTheory.integral_const_mul]
  rfl

end UnsplitHelpers

/-- Paper: §9, eq. (9.4), p. 48.
Unsplit upper bound relating `Sec3.IQ` directly to the full expanded pair sum `IQSum` before
diagonal/off-diagonal splitting (using the corrected Archimedean phase `e(β(a' - a))`, `E-903`). -/
theorem unsplit_9_4 (v : Fin 4 → ℤ) (Υ : Sec3.SmoothWeight)
    (P : Sec3.CircleParams) {N Q : ℝ} (hN : 0 < N) (hQ : 1 ≤ Q) :
    Sec3.IQ v Υ P N Q ≤
      P.U N * (IQSum v Υ P N Q (fun _ _ _ _ _ _ _ _ => True)).re := by
  have hX : 0 < Sec3.paramX N := Real.rpow_pos_of_pos hN _
  have hQ_ceil : 1 ≤ ⌈Q⌉₊ := by
    have : (1 : ℝ) ≤ (⌈Q⌉₊ : ℝ) := hQ.trans (Nat.le_ceil Q)
    exact_mod_cast this
  have hstep_qr : ∀ q ∈ Finset.Ico ⌈Q⌉₊ ⌈2 * Q⌉₊,
      ∀ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
        (∫ β in {β : ℝ | |β| < 1 / ((q : ℝ) * Sec3.paramM N)},
          ‖Sec3.RNU_hat v Υ P N ((r : ℝ) / q + β)‖ ^ 2) ≤
        P.U N * (∑ u ∈ Finset.Ico 1 ⌈P.U N⌉₊,
          ∑ p ∈ Sec3.familyPairs v P N, ∑ p' ∈ Sec3.familyPairs v P N,
            ∑ n ∈ symRes (q0Val q u), ∑ m ∈ symRes (q0Val q u),
              ∑ n' ∈ symRes (q0Val q u), ∑ m' ∈ symRes (q0Val q u),
                (SfEff (Sec5b.tag v p).form q u (r : ℤ) n m *
                  starRingEnd ℂ (SfEff (Sec5b.tag v p').form q u (r : ℤ) n' m') *
                  eqChar q ((r : ℤ) * ((Sec5b.tag v p').shift - (Sec5b.tag v p).shift))) *
                archIntegral Υ N q u (Sec5b.tag v p) (Sec5b.tag v p') n m n' m').re := by
    intro q hq_mem r hr_mem
    have hq : 1 ≤ q := hQ_ceil.trans (Finset.mem_Ico.mp hq_mem).1
    have hr : Nat.Coprime r q := (Finset.mem_filter.mp hr_mem).2
    let fL : ℝ → ℝ := fun β => ‖Sec3.RNU_hat v Υ P N ((r : ℝ) / q + β)‖ ^ 2
    let gU : ℕ → ℝ → ℝ := fun u β =>
      ‖∑ p ∈ Sec3.familyPairs v P N,
        let F := Sec5b.tag v p
        eqChar q (-(r : ℤ) * F.shift) * eChar (-(F.shift : ℝ) * β) *
          (∑ n ∈ symRes (q0Val q u), ∑ m ∈ symRes (q0Val q u),
            lambdaEff F.form Υ (Sec3.paramX N) β q u n m *
            SfEff F.form q u (r : ℤ) n m)‖ ^ 2
    have hfL_int : MeasureTheory.IntegrableOn fL {β : ℝ | |β| < 1 / ((q : ℝ) * Sec3.paramM N)} :=
      integrableOn_abs_lt_real
        ((((continuous_RNU_hat v Υ P hN).comp (continuous_const.add continuous_id)).norm).pow 2) _
    have hgU_cont : ∀ u ∈ Finset.Ico 1 ⌈P.U N⌉₊, Continuous (gU u) := by
      intro u hu_mem
      have hu1 : 1 ≤ u := (Finset.mem_Ico.mp hu_mem).1
      refine (Continuous.norm ?_).pow 2
      refine continuous_finset_sum_complex _ _ fun p _ => ?_
      refine (continuous_const.mul
        (continuous_eChar.comp (continuous_const.mul continuous_id))).mul ?_
      refine continuous_finset_sum_complex _ _ fun n _ =>
        continuous_finset_sum_complex _ _ fun m _ => ?_
      exact (continuous_lambdaEff (Sec5b.tag v p).form Υ hX q u hu1 n m).mul continuous_const
    have hgU_int : ∀ u ∈ Finset.Ico 1 ⌈P.U N⌉₊,
        MeasureTheory.IntegrableOn (gU u) {β : ℝ | |β| < 1 / ((q : ℝ) * Sec3.paramM N)} :=
      fun u hu_mem => integrableOn_abs_lt_real (hgU_cont u hu_mem) _
    have hRHS_int : MeasureTheory.IntegrableOn
        (fun β => P.U N * ∑ u ∈ Finset.Ico 1 ⌈P.U N⌉₊, gU u β)
        {β : ℝ | |β| < 1 / ((q : ℝ) * Sec3.paramM N)} :=
      integrableOn_abs_lt_real
        (continuous_const.mul (continuous_finset_sum_real _ _ fun u hu => hgU_cont u hu)) _
    have hmono : (∫ β in {β : ℝ | |β| < 1 / ((q : ℝ) * Sec3.paramM N)}, fL β) ≤
        ∫ β in {β : ℝ | |β| < 1 / ((q : ℝ) * Sec3.paramM N)},
          P.U N * ∑ u ∈ Finset.Ico 1 ⌈P.U N⌉₊, gU u β :=
      MeasureTheory.integral_mono hfL_int hRHS_int
        (fun β => cauchy_9_3 v Υ P hN q r hq hr β)
    calc (∫ β in {β : ℝ | |β| < 1 / ((q : ℝ) * Sec3.paramM N)}, fL β)
        ≤ ∫ β in {β : ℝ | |β| < 1 / ((q : ℝ) * Sec3.paramM N)},
            P.U N * ∑ u ∈ Finset.Ico 1 ⌈P.U N⌉₊, gU u β := hmono
      _ = P.U N * ∫ β in {β : ℝ | |β| < 1 / ((q : ℝ) * Sec3.paramM N)},
            ∑ u ∈ Finset.Ico 1 ⌈P.U N⌉₊, gU u β := MeasureTheory.integral_const_mul _ _
      _ = P.U N * ∑ u ∈ Finset.Ico 1 ⌈P.U N⌉₊,
            ∫ β in {β : ℝ | |β| < 1 / ((q : ℝ) * Sec3.paramM N)}, gU u β := by
          rw [integral_finset_sum_real _ _ hgU_int]
      _ = P.U N * (∑ u ∈ Finset.Ico 1 ⌈P.U N⌉₊,
            ∑ p ∈ Sec3.familyPairs v P N, ∑ p' ∈ Sec3.familyPairs v P N,
              ∑ n ∈ symRes (q0Val q u), ∑ m ∈ symRes (q0Val q u),
                ∑ n' ∈ symRes (q0Val q u), ∑ m' ∈ symRes (q0Val q u),
                  (SfEff (Sec5b.tag v p).form q u (r : ℤ) n m *
                    starRingEnd ℂ (SfEff (Sec5b.tag v p').form q u (r : ℤ) n' m') *
                    eqChar q ((r : ℤ) * ((Sec5b.tag v p').shift - (Sec5b.tag v p).shift))) *
                  archIntegral Υ N q u (Sec5b.tag v p) (Sec5b.tag v p') n m n' m').re := by
          congr 1
          rw [Complex.re_sum]
          refine Finset.sum_congr rfl fun u hu_mem => ?_
          exact integral_norm_sq_expand v Υ P hN q r u (Finset.mem_Ico.mp hu_mem).1
  unfold Sec3.IQ
  calc ∑ q ∈ Finset.Ico ⌈Q⌉₊ ⌈2 * Q⌉₊, ∑ r ∈ Finset.range q with Nat.Coprime r q,
          ∫ β in {β : ℝ | |β| < 1 / ((q : ℝ) * Sec3.paramM N)},
            ‖Sec3.RNU_hat v Υ P N ((r : ℝ) / q + β)‖ ^ 2
      ≤ ∑ q ∈ Finset.Ico ⌈Q⌉₊ ⌈2 * Q⌉₊, ∑ r ∈ Finset.range q with Nat.Coprime r q,
          P.U N * (∑ u ∈ Finset.Ico 1 ⌈P.U N⌉₊,
            ∑ p ∈ Sec3.familyPairs v P N, ∑ p' ∈ Sec3.familyPairs v P N,
              ∑ n ∈ symRes (q0Val q u), ∑ m ∈ symRes (q0Val q u),
                ∑ n' ∈ symRes (q0Val q u), ∑ m' ∈ symRes (q0Val q u),
                  (SfEff (Sec5b.tag v p).form q u (r : ℤ) n m *
                    starRingEnd ℂ (SfEff (Sec5b.tag v p').form q u (r : ℤ) n' m') *
                    eqChar q ((r : ℤ) * ((Sec5b.tag v p').shift - (Sec5b.tag v p).shift))) *
                  archIntegral Υ N q u (Sec5b.tag v p) (Sec5b.tag v p') n m n' m').re :=
        Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun r hr => hstep_qr q hq r hr
    _ = P.U N * (∑ q ∈ Finset.Ico ⌈Q⌉₊ ⌈2 * Q⌉₊, ∑ r ∈ Finset.range q with Nat.Coprime r q,
          ∑ u ∈ Finset.Ico 1 ⌈P.U N⌉₊,
            ∑ p ∈ Sec3.familyPairs v P N, ∑ p' ∈ Sec3.familyPairs v P N,
              ∑ n ∈ symRes (q0Val q u), ∑ m ∈ symRes (q0Val q u),
                ∑ n' ∈ symRes (q0Val q u), ∑ m' ∈ symRes (q0Val q u),
                  (SfEff (Sec5b.tag v p).form q u (r : ℤ) n m *
                    starRingEnd ℂ (SfEff (Sec5b.tag v p').form q u (r : ℤ) n' m') *
                    eqChar q ((r : ℤ) * ((Sec5b.tag v p').shift - (Sec5b.tag v p).shift))) *
                  archIntegral Υ N q u (Sec5b.tag v p) (Sec5b.tag v p') n m n' m').re := by
        simp_rw [← Finset.mul_sum, ← Complex.re_sum]
    _ = P.U N * (IQSum v Υ P N Q (fun _ _ _ _ _ _ _ _ => True)).re := by
        congr 2
        have hswap_r : ∀ q ∈ Finset.Ico ⌈Q⌉₊ ⌈2 * Q⌉₊,
            (∑ r ∈ Finset.range q with Nat.Coprime r q,
              ∑ u ∈ Finset.Ico 1 ⌈P.U N⌉₊,
                ∑ p ∈ Sec3.familyPairs v P N, ∑ p' ∈ Sec3.familyPairs v P N,
                  ∑ n ∈ symRes (q0Val q u), ∑ m ∈ symRes (q0Val q u),
                    ∑ n' ∈ symRes (q0Val q u), ∑ m' ∈ symRes (q0Val q u),
                      (SfEff (Sec5b.tag v p).form q u (r : ℤ) n m *
                        starRingEnd ℂ (SfEff (Sec5b.tag v p').form q u (r : ℤ) n' m') *
                        eqChar q ((r : ℤ) * ((Sec5b.tag v p').shift - (Sec5b.tag v p).shift))) *
                      archIntegral Υ N q u (Sec5b.tag v p) (Sec5b.tag v p') n m n' m') =
            ∑ u ∈ Finset.Ico 1 ⌈P.U N⌉₊,
              ∑ p ∈ Sec3.familyPairs v P N, ∑ p' ∈ Sec3.familyPairs v P N,
                ∑ n ∈ symRes (q0Val q u), ∑ m ∈ symRes (q0Val q u),
                  ∑ n' ∈ symRes (q0Val q u), ∑ m' ∈ symRes (q0Val q u),
                    SsumEff q u (Sec5b.tag v p) (Sec5b.tag v p') n m n' m' *
                      archIntegral Υ N q u (Sec5b.tag v p) (Sec5b.tag v p') n m n' m' := by
          intro q hq_mem
          have hq : 1 ≤ q := hQ_ceil.trans (Finset.mem_Ico.mp hq_mem).1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u hu_mem => ?_
          have hu1 : 1 ≤ u := (Finset.mem_Ico.mp hu_mem).1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p' _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun n' _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m' _ => ?_
          rw [← Finset.sum_mul, ← SsumEff_eq_sum_SfEff q u hq hu1]
        rw [Finset.sum_congr rfl hswap_r, Finset.sum_comm]
        unfold IQSum
        simp only [↓reduceIte]

/-- Paper: §9, eqs. (9.3)–(9.5), p. 48.
Cauchy–Schwarz in $u$, completion (9.2), and diagonal/off-diagonal splitting give
$\mathcal{I}_Q \le \mathcal{I}_Q^{(=)} + \mathcal{I}_Q^{(\neq)}$ for all $N > 0$ and $Q \ge 1$.
Deviation: E-904. Uses the real-norm convention `IQEq`/`IQNe` via the triangle inequality. -/
theorem IQ_le_IQEq_add_IQNe (v : Fin 4 → ℤ) (Υ : Sec3.SmoothWeight) (P : Sec3.CircleParams)
    {N Q : ℝ} (hN : 0 < N) (hQ : 1 ≤ Q) :
    Sec3.IQ v Υ P N Q ≤ IQEq v Υ P N Q + IQNe v Υ P N Q := by
  have hsplit : IQSum v Υ P N Q (fun _ _ _ _ _ _ _ _ => True) =
      IQSum v Υ P N Q (diagPred v) + IQSum v Υ P N Q (offDiagPred v) := by
    classical
    unfold IQSum
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ =>
      Finset.sum_congr rfl fun q _ =>
        Finset.sum_congr rfl fun p _ =>
          Finset.sum_congr rfl fun p' _ =>
            Finset.sum_congr rfl fun n _ =>
              Finset.sum_congr rfl fun m _ =>
                Finset.sum_congr rfl fun n' _ =>
                  Finset.sum_congr rfl fun m' _ => ?_
    by_cases h1 : (Sec5b.tag v p').shift = (Sec5b.tag v p).shift <;>
      simp [diagPred, offDiagPred, h1]
  have hU : 0 ≤ P.U N := by
    unfold Sec3.CircleParams.U Sec3.CircleParams.Q₀ Sec3.paramT
    positivity
  unfold IQEq IQNe IQPart
  rw [← mul_add]
  refine (unsplit_9_4 v Υ P hN hQ).trans ?_
  rw [hsplit]
  refine mul_le_mul_of_nonneg_left ?_ hU
  exact (Complex.re_le_norm _).trans (norm_add_le _ _)

/-- Paper: §9, eq. (9.9), p. 50 (exact additive splitting of the diagonal pair sum).
The diagonal complex pair sum splits exactly into the matching-dual and distinct-dual sub-sums. -/
theorem IQSum_diag_eq_add (v : Fin 4 → ℤ) (Υ : Sec3.SmoothWeight) (P : Sec3.CircleParams)
    (N Q : ℝ) :
    IQSum v Υ P N Q (diagPred v) =
      IQSum v Υ P N Q (dualEqPred v) + IQSum v Υ P N Q (dualNePred v) := by
  classical
  unfold IQSum
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ =>
    Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun p _ =>
        Finset.sum_congr rfl fun p' _ =>
          Finset.sum_congr rfl fun n _ =>
            Finset.sum_congr rfl fun m _ =>
              Finset.sum_congr rfl fun n' _ =>
                Finset.sum_congr rfl fun m' _ => ?_
  by_cases h1 : (Sec5b.tag v p').shift = (Sec5b.tag v p).shift
  · by_cases h2 :
        (Sec5b.tag v p).form.eval (effM u (q0Val q u) m) (-n) =
          (Sec5b.tag v p').form.eval (effM u (q0Val q u) m') (-n')
    · simp [diagPred, dualEqPred, dualNePred, h1, h2]
    · simp [diagPred, dualEqPred, dualNePred, h1, h2]
  · simp [diagPred, dualEqPred, dualNePred, h1]

/-- Paper: §9, eq. (9.9), p. 50.
Triangle inequality from `IQSum_diag_eq_add`:
$\mathcal{I}_Q^{(=)} \le \mathcal{I}_Q^{(=, =)} + \mathcal{I}_Q^{(=, \neq)}$ for all $N \ge 0$.
Deviation: E-904. Taking separate real norms `IQPart` loses exact additivity; the exact
additive partition of eq. (9.9) is preserved both on the complex pair sum (`IQSum_diag_eq_add`)
and on the nonnegative majorant of eq. (9.6) (`lemma9_1RHS_diag_eq_add` in `Apollonian.Sec9b`). -/
theorem IQEq_le_IQEqEq_add_IQEqNe (v : Fin 4 → ℤ) (Υ : Sec3.SmoothWeight)
    (P : Sec3.CircleParams) {N : ℝ} (hN : 0 ≤ N) (Q : ℝ) :
    IQEq v Υ P N Q ≤ IQEqEq v Υ P N Q + IQEqNe v Υ P N Q := by
  unfold IQEq IQEqEq IQEqNe IQPart
  have hU : 0 ≤ P.U N := by
    unfold Sec3.CircleParams.U Sec3.CircleParams.Q₀ Sec3.paramT
    positivity
  rw [IQSum_diag_eq_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) hU

end Apollonian.Sec9
