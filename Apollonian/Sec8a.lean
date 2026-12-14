module

public import Apollonian.Sec3a
public import Apollonian.Sec3b
public import Apollonian.Sec5b1
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Apollonian.Sec8_Imports
import PaperLib.Analysis.Fourier.MultivariatePoissonSummation
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Section 8 (Part a): Minor Arcs II Preliminaries — Reduced Moduli and Poisson Summation (`Apollonian.Sec8a`)

Bourgain–Kontorovich (with Appendix by Varjú), *On the local-global conjecture for integral
Apollonian gaskets*, §8 (Minor arcs II: case $Q_0 \le Q < X$), pp. 43–45, together with the
§7 definitions and Poisson summation identities (eqs. (7.1)–(7.5), pp. 40–41) needed to make
§8 self-contained:

1. Reduced-fraction moduli `q0Val` and `u0Val` ($q_0 = q / (u^2, q)$, $u_0 = u^2 / (u^2, q)$,
   eq. (7.3), p. 40) and their divisibility/coprimality properties.
2. The single-form exponential sum `Rfu_hat` (eqs. (7.1)–(7.2), p. 40) for both even and odd $u$,
   and the reversal-of-summation identity `RNU_hat_eq_sum_Rfu_hat` (eq. (7.1)).
3. The Archimedean oscillatory integral `Jf` (eq. (7.5), p. 41) with nonzero witness `Jf_zero`.
   *(Note: `q0Val`, `u0Val`, `Rfu_hat`, and `Jf` mirror §7 locally while `Apollonian.Sec7` is not
   yet on `main`; once §7 lands, reuse its definitions or bridge `Jf` with the §7 product
   integral via Fubini.)*
4. The odd-$u$ quadratic exponential sum `Sf2` and its exact reductions to `Sec5b.Sf` for odd
   and even $q_0$ (`Sf2_odd`, `Sf2_even_odd_n`, `Sf2_even_even_n`).
5. Two-dimensional Poisson summation identities (`Rfu_hat_poisson_even`, `Rfu_hat_poisson_odd`,
   eq. (7.4), p. 41) for both even and odd $u$, and nonzero witness `exists_Rfu_hat_ne_zero`.

Continued in `Apollonian.Sec8b` (eqs. (8.1)–(8.4), `IQPair`, and Lemma 8.1) and
`Apollonian.Sec8c` (eqs. (8.5)–(8.9), Propositions 8.2–8.4, and Theorem 8.5).
-/

public section

namespace Apollonian.Sec8

/-! ### 1. Reduced-fraction moduli $q_0, u_0$ (Eq. 7.3, p. 40) -/

/-- Paper: §7, eq. (7.3), p. 40; cited in §8, pp. 43, 45.
The reduced denominator $q_0 := q / (u^2, q)$ of the fraction $u^2 / q = u_0 / q_0$. -/
@[expose] def q0Val (q u : ℕ) : ℕ :=
  q / Nat.gcd (u ^ 2) q

/-- Paper: §7, eq. (7.3), p. 40; cited in §8, pp. 43, 45.
The reduced numerator $u_0 := u^2 / (u^2, q)$ of the fraction $u^2 / q = u_0 / q_0$. -/
@[expose] def u0Val (q u : ℕ) : ℕ :=
  u ^ 2 / Nat.gcd (u ^ 2) q

/-- Paper: §7, eq. (7.3), p. 40. For $q \ge 1$, the reduced denominator $q_0 = q / (u^2, q)$
satisfies $1 \le q_0$. -/
theorem q0Val_pos {q u : ℕ} (hq : 1 ≤ q) : 1 ≤ q0Val q u := by
  unfold q0Val
  exact Nat.div_pos (Nat.gcd_le_right (u ^ 2) hq) (Nat.gcd_pos_of_pos_right (u ^ 2) hq)

/-- Paper: §7, eq. (7.3), p. 40. The reduced denominator $q_0 = q / (u^2, q)$ divides $q$. -/
theorem q0Val_dvd (q u : ℕ) : q0Val q u ∣ q :=
  Nat.div_dvd_of_dvd (Nat.gcd_dvd_right (u ^ 2) q)

/-- Paper: §7, eq. (7.3), p. 40. $u^2 / q = u_0 / q_0$ is in lowest terms: $(u_0, q_0) = 1$. -/
theorem coprime_u0Val_q0Val {q u : ℕ} (hq : 1 ≤ q) :
    Nat.Coprime (u0Val q u) (q0Val q u) :=
  Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right (u ^ 2) hq)

/-- Paper: §7, eq. (7.3), p. 40; §8, proof of Lemma 8.1, pp. 44–45.
For $q \ge 1$ and $u \ge 1$, $q / q_0 = (u^2, q) \le u^2$. -/
theorem q_div_q0Val_le_sq {q u : ℕ} (hq : 1 ≤ q) (hu : 1 ≤ u) :
    (q : ℝ) / (q0Val q u : ℝ) ≤ (u : ℝ) ^ 2 := by
  have hdvd : Nat.gcd (u ^ 2) q ∣ q := Nat.gcd_dvd_right (u ^ 2) q
  have hq0_pos : (0 : ℝ) < (q0Val q u : ℝ) := by
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (q0Val_pos (u := u) hq)
  rw [div_le_iff₀ hq0_pos]
  have hmul : q = q0Val q u * Nat.gcd (u ^ 2) q := (Nat.div_mul_cancel hdvd).symm
  have hle : Nat.gcd (u ^ 2) q ≤ u ^ 2 := Nat.gcd_le_left q (by positivity)
  have hmul' : (q : ℝ) = (Nat.gcd (u ^ 2) q : ℝ) * (q0Val q u : ℝ) := by
    rw [mul_comm]; exact_mod_cast hmul
  rw [hmul']
  have hle' : (Nat.gcd (u ^ 2) q : ℝ) ≤ (u : ℝ) ^ 2 := by exact_mod_cast hle
  nlinarith

/-- Non-vacuity witness for `q0Val` and `u0Val` at both even and odd `u`. -/
theorem q0Val_u0Val_witness :
    q0Val 12 2 = 3 ∧ u0Val 12 2 = 1 ∧ q0Val 15 3 = 5 ∧ u0Val 15 3 = 3 := by
  decide

/-! ### 2. Single-form sums `Rfu_hat`, integral `Jf`, and odd-$u$ sum `Sf2` (Eqs. 7.1–7.5) -/

/-- Paper: §7, eqs. (7.1)–(7.2), p. 40; used in §8, eqs. (8.1)–(8.2), pp. 43–44.
The single-form exponential sum
$$\widehat{\mathcal{R}}_{f, u}(\theta) := \sum_{2x \equiv 0 \pmod u} \sum_{y \equiv 0 \pmod u}
\Upsilon\!\left(\frac{2x}{X}\right) \Upsilon\!\left(\frac{y}{X}\right) e(\theta f(2x, y)),$$
defined uniformly for both even and odd $u \ge 1$. For even $u$ this equals (7.2), and for odd $u$
it equals $\sum_{x, y \in \mathbb{Z}} \Upsilon(2xu/X)\Upsilon(yu/X) e(\theta f(2xu, yu))$. -/
@[expose] noncomputable def Rfu_hat (f : Sec5b.BinaryQuadForm) (Υ : Sec3.SmoothWeight)
    (X : ℝ) (u : ℕ) (θ : ℝ) : ℂ :=
  ∑ᶠ xy : ℤ × ℤ,
    if (u : ℤ) ∣ 2 * xy.1 ∧ (u : ℤ) ∣ xy.2 then
      ((Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) : ℝ) : ℂ) *
        eChar (θ * (f.eval (2 * xy.1) xy.2 : ℝ))
    else 0

/-- Paper: §7, eq. (7.1), p. 40; cited in §8, p. 43.
Reversing the order of summation in (3.9) expresses $\widehat{\mathcal{R}_N^U}(\theta)$ as
$$\widehat{\mathcal{R}_N^U}(\theta) = \sum_{1 \le u < U} \mu(u) \sum_{\mathfrak{f} \in \mathfrak{F}}
e(-a\theta) \widehat{\mathcal{R}}_{f, u}(\theta),$$
where $\mathfrak{f} = f - a$ (`Sec5b.tag v p`). -/
theorem RNU_hat_eq_sum_Rfu_hat (v : Fin 4 → ℤ) (Υ : Sec3.SmoothWeight)
    (P : Sec3.CircleParams) {N : ℝ} (hN : 0 < N) (θ : ℝ) :
    Sec3.RNU_hat v Υ P N θ =
      ∑ u ∈ Finset.Ico 1 ⌈P.U N⌉₊, (ArithmeticFunction.moebius u : ℂ) *
        ∑ p ∈ Sec3.familyPairs v P N,
          eChar (-(θ * ((Sec5b.tag v p).shift : ℝ))) *
            Rfu_hat (Sec5b.tag v p).form Υ (Sec3.paramX N) u θ := by
  set X : ℝ := Sec3.paramX N
  have hX : 0 < X := Real.rpow_pos_of_pos hN _
  set box : Finset (ℤ × ℤ) := Finset.Icc 1 ⌈X⌉ ×ˢ Finset.Icc 1 ⌈2 * X⌉
  have hmem_box : ∀ xy : ℤ × ℤ,
      Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) ≠ 0 → xy ∈ box := by
    intro xy hne
    have h1 : 2 * (xy.1 : ℝ) / X ∈ Set.Icc (1 : ℝ) 2 :=
      Υ.tsupport_subset (subset_tsupport _ (left_ne_zero_of_mul hne))
    have h2 : (xy.2 : ℝ) / X ∈ Set.Icc (1 : ℝ) 2 :=
      Υ.tsupport_subset (subset_tsupport _ (right_ne_zero_of_mul hne))
    have hx_lo : X ≤ 2 * (xy.1 : ℝ) := by linarith [(le_div_iff₀ hX).mp h1.1]
    have hx_hi : 2 * (xy.1 : ℝ) ≤ 2 * X := (div_le_iff₀ hX).mp h1.2
    have hy_lo : X ≤ (xy.2 : ℝ) := by linarith [(le_div_iff₀ hX).mp h2.1]
    have hy_hi : (xy.2 : ℝ) ≤ 2 * X := (div_le_iff₀ hX).mp h2.2
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · have : (0 : ℤ) < xy.1 := by exact_mod_cast (by linarith : (0 : ℝ) < (xy.1 : ℝ))
      omega
    · exact Int.le_ceil_iff.mpr (by linarith [Int.le_ceil X])
    · have : (0 : ℤ) < xy.2 := by exact_mod_cast (by linarith : (0 : ℝ) < (xy.2 : ℝ))
      omega
    · exact Int.le_ceil_iff.mpr (by linarith [Int.le_ceil (2 * X)])
  have heChar_split : ∀ (p : Gamma × Gamma) (xy : ℤ × ℤ),
      eChar (θ * ((Sec5b.tag v p).eval (2 * xy.1) xy.2 : ℝ)) =
        eChar (-(θ * ((Sec5b.tag v p).shift : ℝ))) *
          eChar (θ * ((Sec5b.tag v p).form.eval (2 * xy.1) xy.2 : ℝ)) := by
    intro p xy
    unfold eChar Sec5b.ShiftedQuadForm.eval
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hdiv_eq : ∀ xy ∈ box,
      (∑ u ∈ (Int.gcd (2 * xy.1) xy.2).divisors with ((u : ℕ) : ℝ) < P.U N,
          (ArithmeticFunction.moebius u : ℂ)) =
        ∑ u ∈ Finset.Ico 1 ⌈P.U N⌉₊,
          if (u : ℤ) ∣ 2 * xy.1 ∧ (u : ℤ) ∣ xy.2 then
            (ArithmeticFunction.moebius u : ℂ)
          else 0 := by
    intro xy hxy
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hxy
    have hy_ne : xy.2 ≠ 0 := by omega
    have hgcd_ne : Int.gcd (2 * xy.1) xy.2 ≠ 0 := by
      intro h0
      exact hy_ne ((Int.gcd_eq_zero_iff.mp h0).2)
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext u
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Ico, Nat.lt_ceil]
    constructor
    · rintro ⟨⟨hdvd, _⟩, hlt⟩
      have hu_ne : u ≠ 0 := fun h0 => hgcd_ne (zero_dvd_iff.mp (h0 ▸ hdvd))
      have hzdvd : (u : ℤ) ∣ (Int.gcd (2 * xy.1) xy.2 : ℤ) := Int.ofNat_dvd.mpr hdvd
      exact ⟨⟨Nat.one_le_iff_ne_zero.mpr hu_ne, hlt⟩,
        hzdvd.trans (Int.gcd_dvd_left _ _), hzdvd.trans (Int.gcd_dvd_right _ _)⟩
    · rintro ⟨⟨_, hlt⟩, h1, h2⟩
      exact ⟨⟨Int.dvd_gcd h1 h2, hgcd_ne⟩, hlt⟩
  have hLHS : Sec3.RNU_hat v Υ P N θ =
      ∑ p ∈ Sec3.familyPairs v P N, ∑ xy ∈ box,
        ((Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) : ℝ) : ℂ) *
          (∑ u ∈ Finset.Ico 1 ⌈P.U N⌉₊,
            if (u : ℤ) ∣ 2 * xy.1 ∧ (u : ℤ) ∣ xy.2 then
              (ArithmeticFunction.moebius u : ℂ)
            else 0) *
          (eChar (-(θ * ((Sec5b.tag v p).shift : ℝ))) *
            eChar (θ * ((Sec5b.tag v p).form.eval (2 * xy.1) xy.2 : ℝ))) := by
    unfold Sec3.RNU_hat
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [finsum_eq_sum_of_support_subset _ (s := box)]
    · refine Finset.sum_congr rfl fun xy hxy => ?_
      rw [heChar_split p xy, Complex.ofReal_mul, Complex.ofReal_sum]
      simp only [Complex.ofReal_intCast]
      rw [hdiv_eq xy hxy]
    · intro xy hxy
      rw [Function.mem_support] at hxy
      refine Finset.mem_coe.mpr (hmem_box xy fun h0 => hxy ?_)
      simp [X, h0]
  have hRHS_Rfu : ∀ (u : ℕ) (p : Gamma × Gamma),
      Rfu_hat (Sec5b.tag v p).form Υ X u θ =
        ∑ xy ∈ box,
          if (u : ℤ) ∣ 2 * xy.1 ∧ (u : ℤ) ∣ xy.2 then
            ((Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) : ℝ) : ℂ) *
              eChar (θ * ((Sec5b.tag v p).form.eval (2 * xy.1) xy.2 : ℝ))
          else 0 := by
    intro u p
    unfold Rfu_hat
    refine finsum_eq_sum_of_support_subset _ (s := box) fun xy hxy => ?_
    rw [Function.mem_support] at hxy
    refine Finset.mem_coe.mpr (hmem_box xy fun h0 => hxy ?_)
    split_ifs <;> simp [h0]
  rw [hLHS]
  simp_rw [hRHS_Rfu, Finset.mul_sum, Finset.sum_mul]
  calc ∑ p ∈ Sec3.familyPairs v P N, ∑ xy ∈ box, ∑ u ∈ Finset.Ico 1 ⌈P.U N⌉₊,
          ((Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) : ℝ) : ℂ) *
            (if (u : ℤ) ∣ 2 * xy.1 ∧ (u : ℤ) ∣ xy.2 then
              (ArithmeticFunction.moebius u : ℂ) else 0) *
            (eChar (-(θ * ((Sec5b.tag v p).shift : ℝ))) *
              eChar (θ * ((Sec5b.tag v p).form.eval (2 * xy.1) xy.2 : ℝ)))
      = ∑ p ∈ Sec3.familyPairs v P N, ∑ u ∈ Finset.Ico 1 ⌈P.U N⌉₊, ∑ xy ∈ box,
          ((Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) : ℝ) : ℂ) *
            (if (u : ℤ) ∣ 2 * xy.1 ∧ (u : ℤ) ∣ xy.2 then
              (ArithmeticFunction.moebius u : ℂ) else 0) *
            (eChar (-(θ * ((Sec5b.tag v p).shift : ℝ))) *
              eChar (θ * ((Sec5b.tag v p).form.eval (2 * xy.1) xy.2 : ℝ))) := by
        refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
    _ = ∑ u ∈ Finset.Ico 1 ⌈P.U N⌉₊, ∑ p ∈ Sec3.familyPairs v P N, ∑ xy ∈ box,
          ((Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) : ℝ) : ℂ) *
            (if (u : ℤ) ∣ 2 * xy.1 ∧ (u : ℤ) ∣ xy.2 then
              (ArithmeticFunction.moebius u : ℂ) else 0) *
            (eChar (-(θ * ((Sec5b.tag v p).shift : ℝ))) *
              eChar (θ * ((Sec5b.tag v p).form.eval (2 * xy.1) xy.2 : ℝ))) :=
        Finset.sum_comm
    _ = ∑ u ∈ Finset.Ico 1 ⌈P.U N⌉₊, ∑ p ∈ Sec3.familyPairs v P N, ∑ xy ∈ box,
          (ArithmeticFunction.moebius u : ℂ) *
            (eChar (-(θ * ((Sec5b.tag v p).shift : ℝ))) *
              if (u : ℤ) ∣ 2 * xy.1 ∧ (u : ℤ) ∣ xy.2 then
                ((Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) : ℝ) : ℂ) *
                  eChar (θ * ((Sec5b.tag v p).form.eval (2 * xy.1) xy.2 : ℝ))
              else 0) := by
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun p _ =>
          Finset.sum_congr rfl fun xy _ => ?_
        split_ifs <;> ring

/-- Paper: §7, eq. (7.5), p. 41; used in §8, eqs. (8.1)–(8.2), pp. 43–44.
The Archimedean oscillatory integral
$$\mathcal{J}_f(X, \beta; \xi, \eta) := \iint_{\mathbb{R}^2}
\Upsilon\!\left(\frac{x}{X}\right) \Upsilon\!\left(\frac{y}{X}\right)
e(\beta f(x, y) - \xi x - \eta y)\,dx\,dy.$$ -/
@[expose] noncomputable def Jf (f : Sec5b.BinaryQuadForm) (Υ : Sec3.SmoothWeight)
    (X β ξ η : ℝ) : ℂ :=
  ∫ x : ℝ, ∫ y : ℝ,
    ((Υ (x / X) * Υ (y / X) : ℝ) : ℂ) *
      eChar (β * ((f.A : ℝ) * x ^ 2 + 2 * (f.B : ℝ) * x * y + (f.C : ℝ) * y ^ 2) -
        ξ * x - η * y)

/-- Sanity and nonzero witness for `Jf`: at $\beta = \xi = \eta = 0$ and $X > 0$,
$\mathcal{J}_f(X, 0; 0, 0) = X^2 \neq 0$ (since $\int \Upsilon = 1$). -/
theorem Jf_zero (f : Sec5b.BinaryQuadForm) (Υ : Sec3.SmoothWeight) {X : ℝ} (hX : 0 < X) :
    Jf f Υ X 0 0 0 = (X : ℂ) ^ 2 := by
  unfold Jf
  have hzero : ∀ x y : ℝ,
      eChar (0 * ((f.A : ℝ) * x ^ 2 + 2 * (f.B : ℝ) * x * y + (f.C : ℝ) * y ^ 2) -
        0 * x - 0 * y) = 1 := by
    intro x y
    simp [eChar]
  simp_rw [hzero, mul_one, Complex.ofReal_mul]
  have hint : ∫ t : ℝ, Υ (t / X) = X := by
    rw [MeasureTheory.Measure.integral_comp_div (fun t => Υ t) X, Υ.integral_eq_one,
      abs_of_pos hX, smul_eq_mul, mul_one]
  have hintC : ∫ t : ℝ, (Υ (t / X) : ℂ) = (X : ℂ) := by
    rw [integral_complex_ofReal, hint]
  simp_rw [MeasureTheory.integral_const_mul, hintC, MeasureTheory.integral_mul_const, hintC, sq]

/-- Paper: §7, p. 40 (odd-$u$ case, *"the other case being handled similarly"*); §8, pp. 43–45.
The normalized two-variable quadratic exponential sum arising from Poisson summation for odd $u$:
$$\mathcal{S}_{f, 2}(q_0, r; n, m) := \frac{1}{q_0^2}
\sum_{k \bmod q_0} \sum_{\ell \bmod q_0} e_{q_0}(r f(2k, \ell) + n k + m \ell).$$ -/
@[expose] noncomputable def Sf2 (f : Sec5b.BinaryQuadForm) (q₀ : ℕ) (r n m : ℤ) : ℂ :=
  (1 / ((q₀ : ℂ) ^ 2)) *
    ∑ k ∈ Finset.range q₀, ∑ l ∈ Finset.range q₀,
      eqChar q₀ (r * f.eval (2 * (k : ℤ)) (l : ℤ) + n * (k : ℤ) + m * (l : ℤ))

/-- Nonzero witness for `Sf2`: at $q_0 = 1$, $\mathcal{S}_{f, 2}(1, r; n, m) = 1$. -/
theorem Sf2_one (f : Sec5b.BinaryQuadForm) (r n m : ℤ) : Sf2 f 1 r n m = 1 := by
  unfold Sf2 eqChar eChar
  simp only [Nat.cast_one, one_pow, div_one, Finset.range_one, Finset.sum_singleton,
    CharP.cast_eq_zero, mul_zero, add_zero, div_one, one_mul]
  have h1 : ∀ z : ℤ, Complex.exp (2 * ↑Real.pi * Complex.I * (z : ℂ)) = 1 := by
    intro z
    have : 2 * (Real.pi : ℂ) * Complex.I * (z : ℂ) = (z : ℂ) * (2 * Real.pi * Complex.I) := by
      ring
    rw [this]
    exact Complex.exp_int_mul_two_pi_mul_I z
  simpa [mul_assoc] using h1 (r * f.eval 0 0)

/-- Nonzero witness for `Sf2` at even modulus $q_0 = 2$: for $f(x, y) = x^2 + y^2$,
$\mathcal{S}_{f, 2}(2, 1; 0, 1) = 1$. -/
theorem Sf2_two_sumSqForm : Sf2 Sec5b.sumSqForm.form 2 1 0 1 = 1 := by
  have heven : ∀ z : ℤ, (2 : ℤ) ∣ z → eqChar 2 z = 1 := by
    rintro z ⟨k, rfl⟩
    unfold eqChar eChar
    push_cast
    have hmul : (2 : ℂ) * Real.pi * Complex.I * ((2 * (k : ℂ)) / 2) =
        (k : ℂ) * (2 * Real.pi * Complex.I) := by ring
    rw [hmul]
    exact Complex.exp_int_mul_two_pi_mul_I k
  unfold Sf2
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Finset.sum_range_succ]
  have h00 : eqChar 2 (1 * Sec5b.sumSqForm.form.eval (2 * 0) 0 + 0 * 0 + 1 * 0) = 1 :=
    heven _ ⟨0, by decide⟩
  have h01 : eqChar 2 (1 * Sec5b.sumSqForm.form.eval (2 * 0) 1 + 0 * 0 + 1 * 1) = 1 :=
    heven _ ⟨1, by decide⟩
  have h10 : eqChar 2 (1 * Sec5b.sumSqForm.form.eval (2 * 1) 0 + 0 * 1 + 1 * 0) = 1 :=
    heven _ ⟨2, by decide⟩
  have h11 : eqChar 2 (1 * Sec5b.sumSqForm.form.eval (2 * 1) 1 + 0 * 1 + 1 * 1) = 1 :=
    heven _ ⟨3, by decide⟩
  simp only [Nat.cast_zero, Nat.cast_one]
  rw [h00, h01, h10, h11]
  norm_num

section Sf2Helpers

private theorem eChar_add (x y : ℝ) : eChar (x + y) = eChar x * eChar y := by
  unfold eChar
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem eChar_int (z : ℤ) : eChar (z : ℝ) = 1 := by
  unfold eChar
  have h : (2 : ℂ) * ↑Real.pi * Complex.I * ((z : ℝ) : ℂ) =
      (z : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    push_cast; ring
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I z

private theorem eqChar_add (q : ℕ) (x y : ℤ) : eqChar q (x + y) = eqChar q x * eqChar q y := by
  unfold eqChar
  rw [← eChar_add]
  congr 1
  push_cast
  ring

private theorem eqChar_eq_of_dvd {q : ℕ} (hq : 1 ≤ q) {x y : ℤ}
    (hdvd : (q : ℤ) ∣ (x - y)) : eqChar q x = eqChar q y := by
  rcases hdvd with ⟨t, ht⟩
  have hxy : x = y + (q : ℤ) * t := by omega
  rw [hxy, eqChar_add]
  have hqt : eqChar q ((q : ℤ) * t) = 1 := by
    unfold eqChar
    have hq0 : (q : ℝ) ≠ 0 := by positivity
    have hdiv : (((q : ℤ) * t : ℤ) : ℝ) / (q : ℝ) = (t : ℝ) := by
      push_cast
      field_simp [hq0]
    rw [hdiv]
    exact eChar_int t
  rw [hqt, mul_one]

private theorem eqChar_half_odd {h : ℕ} (hh : 1 ≤ h) {n : ℤ} (hn : Odd n) :
    eqChar (2 * h) (n * (h : ℤ)) = -1 := by
  rcases hn with ⟨t, rfl⟩
  unfold eqChar
  have hh0 : (h : ℝ) ≠ 0 := by positivity
  have hdiv : (((2 * t + 1) * (h : ℤ) : ℤ) : ℝ) / ((2 * h : ℕ) : ℝ) = (t : ℝ) + 1 / 2 := by
    push_cast
    field_simp [hh0]
  rw [hdiv, eChar_add, eChar_int, one_mul]
  unfold eChar
  have hpi : (2 : ℂ) * ↑Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ) = ↑Real.pi * Complex.I := by
    push_cast; ring
  rw [hpi, Complex.exp_pi_mul_I]

private theorem eqChar_half_even {h : ℕ} (hh : 1 ≤ h) {n : ℤ} (hn : Even n) :
    eqChar (2 * h) (n * (h : ℤ)) = 1 := by
  rcases hn with ⟨t, rfl⟩
  have hdvd : ((2 * h : ℕ) : ℤ) ∣ ((t + t) * (h : ℤ) - 0) :=
    ⟨t, by push_cast; ring⟩
  rw [eqChar_eq_of_dvd (by omega) hdvd]
  unfold eqChar
  simp [eChar]

private theorem binaryQuadForm_eval_mod (f : Sec5b.BinaryQuadForm) {q x₁ x₂ y₁ y₂ : ℤ}
    (hx : q ∣ (x₁ - x₂)) (hy : q ∣ (y₁ - y₂)) :
    q ∣ (f.eval x₁ y₁ - f.eval x₂ y₂) := by
  rcases hx with ⟨a, ha⟩
  rcases hy with ⟨b, hb⟩
  have hx1 : x₁ = x₂ + q * a := by omega
  have hy1 : y₁ = y₂ + q * b := by omega
  rw [hx1, hy1]
  unfold Sec5b.BinaryQuadForm.eval
  exact ⟨f.A * (2 * x₂ * a + q * a ^ 2) + 2 * f.B * (x₂ * b + a * y₂ + q * a * b) +
      f.C * (2 * y₂ * b + q * b ^ 2), by ring⟩

private theorem binaryQuadForm_eval_scale (f : Sec5b.BinaryQuadForm) (c x y : ℤ) :
    f.eval (c * x) (c * y) = c ^ 2 * f.eval x y := by
  unfold Sec5b.BinaryQuadForm.eval
  ring

private theorem sum_range_two_mul (G : ℕ → ℂ) (h : ℕ) :
    ∑ k ∈ Finset.range (2 * h), G k = ∑ j ∈ Finset.range h, (G (2 * j) + G (2 * j + 1)) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [show 2 * (h + 1) = 2 * h + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, add_assoc]

end Sf2Helpers

/-- Paper: §7, p. 40; §8, pp. 44–45 (odd-$u$ reduction for odd $q_0$).
When $q_0 \ge 1$ is odd, substituting $\ell \mapsto 2\ell \pmod{q_0}$ identifies
$\mathcal{S}_{f, 2}(q_0, r; n, m) = \mathcal{S}_f(q_0, 4r; n, 2m)$, allowing `Sec5b.lemma5_7`
to be applied directly. -/
theorem Sf2_odd (f : Sec5b.BinaryQuadForm) {q₀ : ℕ} (hq₀ : 1 ≤ q₀) (hodd : Odd q₀)
    (r n m : ℤ) :
    Sf2 f q₀ r n m = Sec5b.Sf f q₀ (4 * r) n (2 * m) := by
  rcases hodd with ⟨h, hq₀_eq⟩
  have hq₀_pos : 0 < q₀ := by omega
  unfold Sf2 Sec5b.Sf
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  symm
  refine Finset.sum_nbij' (fun l => (2 * l) % q₀) (fun l => ((h + 1) * l) % q₀)
    (fun l _ => Finset.mem_range.mpr (Nat.mod_lt _ hq₀_pos))
    (fun l _ => Finset.mem_range.mpr (Nat.mod_lt _ hq₀_pos))
    (fun l hl => ?_) (fun l hl => ?_) (fun l _ => ?_)
  · have hl_lt : l < q₀ := Finset.mem_range.mp hl
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    have hmul : (h + 1) * (2 * l) = q₀ * l + l := by rw [hq₀_eq]; ring
    rw [hmul, Nat.mul_add_mod, Nat.mod_eq_of_lt hl_lt]
  · have hl_lt : l < q₀ := Finset.mem_range.mp hl
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    have hmul : 2 * ((h + 1) * l) = q₀ * l + l := by rw [hq₀_eq]; ring
    rw [hmul, Nat.mul_add_mod, Nat.mod_eq_of_lt hl_lt]
  · have hscale : (4 * r) * f.eval (k : ℤ) (l : ℤ) = r * f.eval (2 * (k : ℤ)) (2 * (l : ℤ)) := by
      rw [binaryQuadForm_eval_scale]
      ring
    rw [hscale]
    refine eqChar_eq_of_dvd hq₀ ?_
    have hl_dvd : (q₀ : ℤ) ∣ (2 * (l : ℤ) - (((2 * l) % q₀ : ℕ) : ℤ)) := by
      refine ⟨((2 * l / q₀ : ℕ) : ℤ), ?_⟩
      have hdiv := Nat.div_add_mod (2 * l) q₀
      omega
    have hf_dvd : (q₀ : ℤ) ∣ (f.eval (2 * (k : ℤ)) (2 * (l : ℤ)) -
        f.eval (2 * (k : ℤ)) (((2 * l) % q₀ : ℕ) : ℤ)) :=
      binaryQuadForm_eval_mod f (by simp) hl_dvd
    have hdiff : (r * f.eval (2 * (k : ℤ)) (2 * (l : ℤ)) + n * (k : ℤ) + 2 * m * (l : ℤ)) -
        (r * f.eval (2 * (k : ℤ)) (((2 * l) % q₀ : ℕ) : ℤ) + n * (k : ℤ) +
          m * (((2 * l) % q₀ : ℕ) : ℤ)) =
        r * (f.eval (2 * (k : ℤ)) (2 * (l : ℤ)) -
          f.eval (2 * (k : ℤ)) (((2 * l) % q₀ : ℕ) : ℤ)) +
        m * (2 * (l : ℤ) - (((2 * l) % q₀ : ℕ) : ℤ)) := by ring
    rw [hdiff]
    exact dvd_add (dvd_mul_of_dvd_right hf_dvd r) (dvd_mul_of_dvd_right hl_dvd m)

/-- Paper: §7, p. 40; §8, pp. 44–45 (odd-$u$ vanishing for even $q_0$ and odd $n$).
When $q_0 \ge 1$ is even and $n$ is odd, translating $k \mapsto k + q_0 / 2$ negates the sum, so
$\mathcal{S}_{f, 2}(q_0, r; n, m) = 0$. -/
theorem Sf2_even_odd_n (f : Sec5b.BinaryQuadForm) {q₀ : ℕ} (hq₀ : 1 ≤ q₀) (heven : Even q₀)
    (r n m : ℤ) (hn : Odd n) :
    Sf2 f q₀ r n m = 0 := by
  rcases heven with ⟨h, hq₀_eq⟩
  have hh : 1 ≤ h := by omega
  unfold Sf2
  rw [Finset.sum_comm]
  suffices hzero : ∀ l ∈ Finset.range q₀,
      ∑ k ∈ Finset.range q₀,
        eqChar q₀ (r * f.eval (2 * (k : ℤ)) (l : ℤ) + n * (k : ℤ) + m * (l : ℤ)) = 0 by
    rw [Finset.sum_eq_zero hzero, mul_zero]
  intro l _
  rw [hq₀_eq, Finset.sum_range_add]
  have hshift : ∀ k : ℕ,
      eqChar (h + h) (r * f.eval (2 * ((h + k : ℕ) : ℤ)) (l : ℤ) +
          n * ((h + k : ℕ) : ℤ) + m * (l : ℤ)) =
        -eqChar (h + h) (r * f.eval (2 * (k : ℤ)) (l : ℤ) + n * (k : ℤ) + m * (l : ℤ)) := by
    intro k
    have hx_dvd : ((h + h : ℕ) : ℤ) ∣ (2 * ((h + k : ℕ) : ℤ) - 2 * (k : ℤ)) :=
      ⟨1, by push_cast; ring⟩
    have hf_dvd := binaryQuadForm_eval_mod f hx_dvd (y₁ := (l : ℤ)) (y₂ := (l : ℤ)) (by simp)
    have hdvd : ((h + h : ℕ) : ℤ) ∣
        ((r * f.eval (2 * ((h + k : ℕ) : ℤ)) (l : ℤ) + n * ((h + k : ℕ) : ℤ) + m * (l : ℤ)) -
         (r * f.eval (2 * (k : ℤ)) (l : ℤ) + n * (k : ℤ) + m * (l : ℤ) + n * (h : ℤ))) := by
      have hdiff : (r * f.eval (2 * ((h + k : ℕ) : ℤ)) (l : ℤ) + n * ((h + k : ℕ) : ℤ) + m * (l : ℤ)) -
          (r * f.eval (2 * (k : ℤ)) (l : ℤ) + n * (k : ℤ) + m * (l : ℤ) + n * (h : ℤ)) =
          r * (f.eval (2 * ((h + k : ℕ) : ℤ)) (l : ℤ) - f.eval (2 * (k : ℤ)) (l : ℤ)) := by
        push_cast; ring
      rw [hdiff]
      exact dvd_mul_of_dvd_right hf_dvd r
    rw [eqChar_eq_of_dvd (by omega) hdvd, eqChar_add, show h + h = 2 * h by omega,
      eqChar_half_odd hh hn, mul_neg_one]
  simp_rw [hshift, Finset.sum_neg_distrib, add_neg_cancel]

/-- Paper: §7, p. 40; §8, pp. 44–45 (odd-$u$ reduction for even $q_0$ and even $n = 2 n_0$).
When $q_0 \ge 1$ is even, writing $\mathbf{1}_{2 \mid k'} = \frac{1}{2}(1 + e(k'/2))$ expresses
$\mathcal{S}_{f, 2}(q_0, r; 2 n_0, m)$ as the sum of two `Sec5b.Sf` values, allowing
`Sec5b.lemma5_7` to be applied directly. -/
theorem Sf2_even_even_n (f : Sec5b.BinaryQuadForm) {q₀ : ℕ} (hq₀ : 1 ≤ q₀) (heven : Even q₀)
    (r n₀ m : ℤ) :
    Sf2 f q₀ r (2 * n₀) m =
      Sec5b.Sf f q₀ r n₀ m + Sec5b.Sf f q₀ r (n₀ + ((q₀ / 2 : ℕ) : ℤ)) m := by
  rcases heven with ⟨h, hq₀_eq⟩
  have hh : 1 ≤ h := by omega
  have hdiv2 : q₀ / 2 = h := by omega
  have h2h : q₀ = 2 * h := by omega
  rw [hdiv2]
  unfold Sf2 Sec5b.Sf
  rw [← mul_add]
  congr 1
  rw [← Finset.sum_add_distrib]
  simp_rw [← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  symm
  rw [Finset.sum_comm]
  symm
  refine Finset.sum_congr rfl fun l _ => ?_
  have hLHS : ∑ k ∈ Finset.range q₀,
      eqChar q₀ (r * f.eval (2 * (k : ℤ)) (l : ℤ) + 2 * n₀ * (k : ℤ) + m * (l : ℤ)) =
      2 * ∑ k ∈ Finset.range h,
        eqChar q₀ (r * f.eval (2 * (k : ℤ)) (l : ℤ) + n₀ * (2 * (k : ℤ)) + m * (l : ℤ)) := by
    rw [hq₀_eq, Finset.sum_range_add]
    have hshift : ∀ k : ℕ,
        eqChar (h + h) (r * f.eval (2 * ((h + k : ℕ) : ℤ)) (l : ℤ) +
            2 * n₀ * ((h + k : ℕ) : ℤ) + m * (l : ℤ)) =
          eqChar (h + h) (r * f.eval (2 * (k : ℤ)) (l : ℤ) + n₀ * (2 * (k : ℤ)) + m * (l : ℤ)) := by
      intro k
      have hx_dvd : ((h + h : ℕ) : ℤ) ∣ (2 * ((h + k : ℕ) : ℤ) - 2 * (k : ℤ)) :=
        ⟨1, by push_cast; ring⟩
      have hf_dvd := binaryQuadForm_eval_mod f hx_dvd (y₁ := (l : ℤ)) (y₂ := (l : ℤ)) (by simp)
      refine eqChar_eq_of_dvd (by omega) ?_
      have hdiff : (r * f.eval (2 * ((h + k : ℕ) : ℤ)) (l : ℤ) + 2 * n₀ * ((h + k : ℕ) : ℤ) +
            m * (l : ℤ)) -
          (r * f.eval (2 * (k : ℤ)) (l : ℤ) + n₀ * (2 * (k : ℤ)) + m * (l : ℤ)) =
          r * (f.eval (2 * ((h + k : ℕ) : ℤ)) (l : ℤ) - f.eval (2 * (k : ℤ)) (l : ℤ)) +
          ((h + h : ℕ) : ℤ) * n₀ := by
        push_cast; ring
      rw [hdiff]
      exact dvd_add (dvd_mul_of_dvd_right hf_dvd r) (dvd_mul_right _ _)
    have hfirst : ∀ k : ℕ,
        eqChar (h + h) (r * f.eval (2 * (k : ℤ)) (l : ℤ) + 2 * n₀ * (k : ℤ) + m * (l : ℤ)) =
          eqChar (h + h) (r * f.eval (2 * (k : ℤ)) (l : ℤ) + n₀ * (2 * (k : ℤ)) + m * (l : ℤ)) := by
      intro k; congr 1; ring
    simp_rw [hshift, hfirst, two_mul]
  have hRHS : ∑ k ∈ Finset.range q₀,
      (eqChar q₀ (r * f.eval (k : ℤ) (l : ℤ) + n₀ * (k : ℤ) + m * (l : ℤ)) +
        eqChar q₀ (r * f.eval (k : ℤ) (l : ℤ) + (n₀ + (h : ℤ)) * (k : ℤ) + m * (l : ℤ))) =
      2 * ∑ j ∈ Finset.range h,
        eqChar q₀ (r * f.eval (2 * (j : ℤ)) (l : ℤ) + n₀ * (2 * (j : ℤ)) + m * (l : ℤ)) := by
    rw [h2h, sum_range_two_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsplit : ∀ k : ℕ,
        eqChar (2 * h) (r * f.eval (k : ℤ) (l : ℤ) + (n₀ + (h : ℤ)) * (k : ℤ) + m * (l : ℤ)) =
          eqChar (2 * h) (r * f.eval (k : ℤ) (l : ℤ) + n₀ * (k : ℤ) + m * (l : ℤ)) *
            eqChar (2 * h) ((k : ℤ) * (h : ℤ)) := by
      intro k
      rw [← eqChar_add]
      congr 1; ring
    rw [hsplit (2 * j), hsplit (2 * j + 1)]
    have hev : eqChar (2 * h) (((2 * j : ℕ) : ℤ) * (h : ℤ)) = 1 :=
      eqChar_half_even hh ⟨(j : ℤ), by push_cast; ring⟩
    have hod : eqChar (2 * h) (((2 * j + 1 : ℕ) : ℤ) * (h : ℤ)) = -1 :=
      eqChar_half_odd hh ⟨(j : ℤ), by push_cast; ring⟩
    rw [hev, hod]
    push_cast
    ring
  rw [hLHS, hRHS]

section PoissonHelpers

open MeasureTheory
open scoped FourierTransform RealInnerProductSpace ContDiff

private theorem integral_comp_mul_add_pos (H : ℝ → ℂ) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∫ t : ℝ, H (a * t + b) = ((a⁻¹ : ℝ) : ℂ) * ∫ y : ℝ, H y := by
  change ∫ t : ℝ, (fun y => H (y + b)) (a * t) = _
  rw [MeasureTheory.Measure.integral_comp_mul_left (fun y => H (y + b)) a,
    MeasureTheory.integral_add_right_eq_self H b,
    abs_of_pos (inv_pos.mpr ha), Complex.real_smul]

private theorem hasSum_poisson_2d_affine
    (f : Sec5b.BinaryQuadForm) (Υ : Sec3.SmoothWeight)
    {X : ℝ} (hX : 0 < X) (β : ℝ) {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (c₁ c₂ : ℝ) :
    HasSum
      (fun nm : ℤ × ℤ =>
        (1 / ((α₁ : ℂ) * (α₂ : ℂ))) *
          eChar ((nm.1 : ℝ) * c₁ / α₁ + (nm.2 : ℝ) * c₂ / α₂) *
          Jf f Υ X β ((nm.1 : ℝ) / α₁) ((nm.2 : ℝ) / α₂))
      (∑ᶠ xy : ℤ × ℤ,
        ((Υ ((α₁ * (xy.1 : ℝ) + c₁) / X) * Υ ((α₂ * (xy.2 : ℝ) + c₂) / X) : ℝ) : ℂ) *
          eChar (β * ((f.A : ℝ) * (α₁ * (xy.1 : ℝ) + c₁) ^ 2 +
            2 * (f.B : ℝ) * (α₁ * (xy.1 : ℝ) + c₁) * (α₂ * (xy.2 : ℝ) + c₂) +
            (f.C : ℝ) * (α₂ * (xy.2 : ℝ) + c₂) ^ 2))) := by
  let g : EuclideanSpace ℝ (Fin 2) → ℂ := fun v =>
    ((Υ ((α₁ * v 0 + c₁) / X) * Υ ((α₂ * v 1 + c₂) / X) : ℝ) : ℂ) *
      eChar (β * ((f.A : ℝ) * (α₁ * v 0 + c₁) ^ 2 +
        2 * (f.B : ℝ) * (α₁ * v 0 + c₁) * (α₂ * v 1 + c₂) +
        (f.C : ℝ) * (α₂ * v 1 + c₂) ^ 2))
  have hproj0 : ContDiff ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 2) => v 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hproj1 : ContDiff ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 2) => v 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have hu1 : ContDiff ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 2) => α₁ * v 0 + c₁) :=
    (contDiff_const.mul hproj0).add contDiff_const
  have hu2 : ContDiff ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 2) => α₂ * v 1 + c₂) :=
    (contDiff_const.mul hproj1).add contDiff_const
  have hΥ1 : ContDiff ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 2) => Υ ((α₁ * v 0 + c₁) / X)) :=
    Υ.contDiff.comp (hu1.div_const X)
  have hΥ2 : ContDiff ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 2) => Υ ((α₂ * v 1 + c₂) / X)) :=
    Υ.contDiff.comp (hu2.div_const X)
  have hphase : ContDiff ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 2) =>
      β * ((f.A : ℝ) * (α₁ * v 0 + c₁) ^ 2 +
        2 * (f.B : ℝ) * (α₁ * v 0 + c₁) * (α₂ * v 1 + c₂) +
        (f.C : ℝ) * (α₂ * v 1 + c₂) ^ 2)) :=
    contDiff_const.mul
      (((contDiff_const.mul (hu1.pow 2)).add
        ((contDiff_const.mul hu1).mul hu2)).add
        (contDiff_const.mul (hu2.pow 2)))
  have hg_cd_inf : ContDiff ℝ ∞ g := by
    have h1 : ContDiff ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 2) =>
        ((Υ ((α₁ * v 0 + c₁) / X) * Υ ((α₂ * v 1 + c₂) / X) : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (hΥ1.mul hΥ2)
    have h2 : ContDiff ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 2) =>
        eChar (β * ((f.A : ℝ) * (α₁ * v 0 + c₁) ^ 2 +
          2 * (f.B : ℝ) * (α₁ * v 0 + c₁) * (α₂ * v 1 + c₂) +
          (f.C : ℝ) * (α₂ * v 1 + c₂) ^ 2))) := by
      unfold eChar
      exact Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hphase))
    exact h1.mul h2
  have hg_cd : ContDiff ℝ (3 : ℕ) g := hg_cd_inf.of_le (by simp)
  set B₁ : ℝ := (2 * X + |c₁|) / α₁
  set B₂ : ℝ := (2 * X + |c₂|) / α₂
  have hcoord_bound : ∀ s t : ℝ,
      Υ ((α₁ * s + c₁) / X) * Υ ((α₂ * t + c₂) / X) ≠ 0 → |s| ≤ B₁ ∧ |t| ≤ B₂ := by
    intro s t hne
    have h1 : (α₁ * s + c₁) / X ∈ Set.Icc (1 : ℝ) 2 :=
      Υ.tsupport_subset (subset_tsupport _ (left_ne_zero_of_mul hne))
    have h2 : (α₂ * t + c₂) / X ∈ Set.Icc (1 : ℝ) 2 :=
      Υ.tsupport_subset (subset_tsupport _ (right_ne_zero_of_mul hne))
    have hs_lo : X ≤ α₁ * s + c₁ := by linarith [(le_div_iff₀ hX).mp h1.1]
    have hs_hi : α₁ * s + c₁ ≤ 2 * X := (div_le_iff₀ hX).mp h1.2
    have ht_lo : X ≤ α₂ * t + c₂ := by linarith [(le_div_iff₀ hX).mp h2.1]
    have ht_hi : α₂ * t + c₂ ≤ 2 * X := (div_le_iff₀ hX).mp h2.2
    have habs_s : |α₁ * s| ≤ 2 * X + |c₁| := by
      rw [abs_le]
      have hc := neg_abs_le c₁
      have hc' := le_abs_self c₁
      constructor <;> linarith
    have habs_t : |α₂ * t| ≤ 2 * X + |c₂| := by
      rw [abs_le]
      have hc := neg_abs_le c₂
      have hc' := le_abs_self c₂
      constructor <;> linarith
    rw [abs_mul, abs_of_pos hα₁] at habs_s
    rw [abs_mul, abs_of_pos hα₂] at habs_t
    exact ⟨(le_div_iff₀' hα₁).mpr habs_s, (le_div_iff₀' hα₂).mpr habs_t⟩
  have hg_supp : HasCompactSupport g := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (B₁ + B₂)) ?_
    intro v hv
    rw [Function.mem_support] at hv
    have hne : Υ ((α₁ * v 0 + c₁) / X) * Υ ((α₂ * v 1 + c₂) / X) ≠ 0 := by
      intro h0; apply hv; dsimp only [g]; rw [h0, Complex.ofReal_zero, zero_mul]
    have hb := hcoord_bound (v 0) (v 1) hne
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnorm_sq : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    have hB1 : 0 ≤ B₁ := by positivity
    have hB2 : 0 ≤ B₂ := by positivity
    have hle : (v 0) ^ 2 + (v 1) ^ 2 ≤ (B₁ + B₂) ^ 2 := by
      have h0sq : (v 0) ^ 2 ≤ B₁ ^ 2 := by
        rw [← sq_abs (v 0)]
        exact pow_le_pow_left₀ (abs_nonneg _) hb.1 2
      have h1sq : (v 1) ^ 2 ≤ B₂ ^ 2 := by
        rw [← sq_abs (v 1)]
        exact pow_le_pow_left₀ (abs_nonneg _) hb.2 2
      nlinarith
    have hnn : ‖v‖ ^ 2 ≤ (B₁ + B₂) ^ 2 := by linarith
    nlinarith [norm_nonneg v]
  have hFg : ∀ nm : ℤ × ℤ,
      𝓕 g (EuclideanSpace.intPoint (![nm.1, nm.2] : Fin 2 → ℤ)) =
        (1 / ((α₁ : ℂ) * (α₂ : ℂ))) *
          eChar ((nm.1 : ℝ) * c₁ / α₁ + (nm.2 : ℝ) * c₂ / α₂) *
          Jf f Υ X β ((nm.1 : ℝ) / α₁) ((nm.2 : ℝ) / α₂) := by
    intro nm
    rw [Real.fourier_eq']
    let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
    have he : MeasurePreserving e volume volume :=
      (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp
        (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
    let F : ℝ × ℝ → ℂ := fun p =>
      ((Υ ((α₁ * p.1 + c₁) / X) * Υ ((α₂ * p.2 + c₂) / X) : ℝ) : ℂ) *
        eChar (β * ((f.A : ℝ) * (α₁ * p.1 + c₁) ^ 2 +
          2 * (f.B : ℝ) * (α₁ * p.1 + c₁) * (α₂ * p.2 + c₂) +
          (f.C : ℝ) * (α₂ * p.2 + c₂) ^ 2) - (nm.1 : ℝ) * p.1 - (nm.2 : ℝ) * p.2)
    have hinner : ∀ v : EuclideanSpace ℝ (Fin 2),
        Complex.exp (↑(-2 * Real.pi * ⟪v, EuclideanSpace.intPoint (![nm.1, nm.2] : Fin 2 → ℤ)⟫) *
          Complex.I) • g v = F (e v) := by
      intro v
      have hdot : ⟪v, EuclideanSpace.intPoint (![nm.1, nm.2] : Fin 2 → ℤ)⟫ =
          (nm.1 : ℝ) * v 0 + (nm.2 : ℝ) * v 1 := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]
        simp only [EuclideanSpace.intPoint_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          RCLike.inner_apply, conj_trivial]
      have he0 : (e v).1 = v 0 := rfl
      have he1 : (e v).2 = v 1 := rfl
      rw [hdot, smul_eq_mul]
      dsimp only [g, F]
      rw [he0, he1, ← mul_assoc, mul_comm (Complex.exp _), mul_assoc]
      congr 1
      unfold eChar
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    simp_rw [hinner]
    rw [he.integral_comp' F]
    have hF_int : Integrable F (volume.prod volume) := by
      have hF_cont : Continuous F := by
        have hc1 : Continuous (fun p : ℝ × ℝ => α₁ * p.1 + c₁) :=
          (continuous_const.mul continuous_fst).add continuous_const
        have hc2 : Continuous (fun p : ℝ × ℝ => α₂ * p.2 + c₂) :=
          (continuous_const.mul continuous_snd).add continuous_const
        have hΥc : Continuous (fun p : ℝ × ℝ =>
            ((Υ ((α₁ * p.1 + c₁) / X) * Υ ((α₂ * p.2 + c₂) / X) : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.comp
            ((Υ.contDiff.continuous.comp (hc1.div_const X)).mul
              (Υ.contDiff.continuous.comp (hc2.div_const X)))
        have hph : Continuous (fun p : ℝ × ℝ =>
            β * ((f.A : ℝ) * (α₁ * p.1 + c₁) ^ 2 +
              2 * (f.B : ℝ) * (α₁ * p.1 + c₁) * (α₂ * p.2 + c₂) +
              (f.C : ℝ) * (α₂ * p.2 + c₂) ^ 2) - (nm.1 : ℝ) * p.1 - (nm.2 : ℝ) * p.2) :=
          ((continuous_const.mul
            (((continuous_const.mul (hc1.pow 2)).add
              ((continuous_const.mul hc1).mul hc2)).add
              (continuous_const.mul (hc2.pow 2)))).sub
            (continuous_const.mul continuous_fst)).sub
            (continuous_const.mul continuous_snd)
        have hec : Continuous (fun p : ℝ × ℝ =>
            eChar (β * ((f.A : ℝ) * (α₁ * p.1 + c₁) ^ 2 +
              2 * (f.B : ℝ) * (α₁ * p.1 + c₁) * (α₂ * p.2 + c₂) +
              (f.C : ℝ) * (α₂ * p.2 + c₂) ^ 2) - (nm.1 : ℝ) * p.1 - (nm.2 : ℝ) * p.2)) := by
          unfold eChar
          exact Complex.continuous_exp.comp
            (continuous_const.mul (Complex.continuous_ofReal.comp hph))
        exact hΥc.mul hec
      have hF_supp : HasCompactSupport F := by
        refine HasCompactSupport.of_support_subset_isCompact
          ((isCompact_Icc (a := -B₁) (b := B₁)).prod (isCompact_Icc (a := -B₂) (b := B₂))) ?_
        rintro ⟨s, t⟩ hst
        rw [Function.mem_support] at hst
        have hne : Υ ((α₁ * s + c₁) / X) * Υ ((α₂ * t + c₂) / X) ≠ 0 := by
          intro h0; apply hst; dsimp only [F]; rw [h0, Complex.ofReal_zero, zero_mul]
        have hb := hcoord_bound s t hne
        exact ⟨abs_le.mp hb.1, abs_le.mp hb.2⟩
      exact hF_cont.integrable_of_hasCompactSupport hF_supp
    change ∫ p : ℝ × ℝ, F p ∂(volume.prod volume) = _
    rw [MeasureTheory.integral_prod F hF_int]
    have hrewrite : ∀ s t : ℝ,
        F (s, t) =
          eChar ((nm.1 : ℝ) * c₁ / α₁ + (nm.2 : ℝ) * c₂ / α₂) *
            (((Υ ((α₁ * s + c₁) / X) * Υ ((α₂ * t + c₂) / X) : ℝ) : ℂ) *
              eChar (β * ((f.A : ℝ) * (α₁ * s + c₁) ^ 2 +
                2 * (f.B : ℝ) * (α₁ * s + c₁) * (α₂ * t + c₂) +
                (f.C : ℝ) * (α₂ * t + c₂) ^ 2) -
                ((nm.1 : ℝ) / α₁) * (α₁ * s + c₁) - ((nm.2 : ℝ) / α₂) * (α₂ * t + c₂))) := by
      intro s t
      dsimp only [F]
      rw [mul_left_comm, ← eChar_add]
      congr 2
      have hα₁' : α₁ ≠ 0 := hα₁.ne'
      have hα₂' : α₂ ≠ 0 := hα₂.ne'
      field_simp [hα₁', hα₂']
      ring
    simp_rw [hrewrite, MeasureTheory.integral_const_mul]
    have hinner_t : ∀ s : ℝ,
        (∫ t : ℝ,
          ((Υ ((α₁ * s + c₁) / X) * Υ ((α₂ * t + c₂) / X) : ℝ) : ℂ) *
            eChar (β * ((f.A : ℝ) * (α₁ * s + c₁) ^ 2 +
              2 * (f.B : ℝ) * (α₁ * s + c₁) * (α₂ * t + c₂) +
              (f.C : ℝ) * (α₂ * t + c₂) ^ 2) -
              ((nm.1 : ℝ) / α₁) * (α₁ * s + c₁) - ((nm.2 : ℝ) / α₂) * (α₂ * t + c₂))) =
        ((α₂⁻¹ : ℝ) : ℂ) *
          ∫ y : ℝ,
            ((Υ ((α₁ * s + c₁) / X) * Υ (y / X) : ℝ) : ℂ) *
              eChar (β * ((f.A : ℝ) * (α₁ * s + c₁) ^ 2 +
                2 * (f.B : ℝ) * (α₁ * s + c₁) * y +
                (f.C : ℝ) * y ^ 2) -
                ((nm.1 : ℝ) / α₁) * (α₁ * s + c₁) - ((nm.2 : ℝ) / α₂) * y) := by
      intro s
      exact integral_comp_mul_add_pos (fun y =>
        ((Υ ((α₁ * s + c₁) / X) * Υ (y / X) : ℝ) : ℂ) *
          eChar (β * ((f.A : ℝ) * (α₁ * s + c₁) ^ 2 +
            2 * (f.B : ℝ) * (α₁ * s + c₁) * y +
            (f.C : ℝ) * y ^ 2) -
            ((nm.1 : ℝ) / α₁) * (α₁ * s + c₁) - ((nm.2 : ℝ) / α₂) * y)) hα₂ c₂
    simp_rw [hinner_t, MeasureTheory.integral_const_mul]
    let K : ℝ → ℂ := fun x =>
      ∫ y : ℝ,
        ((Υ (x / X) * Υ (y / X) : ℝ) : ℂ) *
          eChar (β * ((f.A : ℝ) * x ^ 2 +
            2 * (f.B : ℝ) * x * y + (f.C : ℝ) * y ^ 2) -
            ((nm.1 : ℝ) / α₁) * x - ((nm.2 : ℝ) / α₂) * y)
    have houter_s : ∫ s : ℝ, K (α₁ * s + c₁) = ((α₁⁻¹ : ℝ) : ℂ) * ∫ x : ℝ, K x :=
      integral_comp_mul_add_pos K hα₁ c₁
    change eChar _ * (((α₂⁻¹ : ℝ) : ℂ) * ∫ s : ℝ, K (α₁ * s + c₁)) = _
    rw [houter_s]
    have hJf : ∫ x : ℝ, K x = Jf f Υ X β ((nm.1 : ℝ) / α₁) ((nm.2 : ℝ) / α₂) := rfl
    rw [hJf]
    push_cast
    ring
  have hsum_norm := EuclideanSpace.summable_norm_fourier_of_contDiff_hasCompactSupport
    (n := 2) (N := 3) (by decide) hg_cd hg_supp
  have hsum_F : Summable fun m : Fin 2 → ℤ => 𝓕 g (EuclideanSpace.intPoint m) := hsum_norm.of_norm
  have hpoiss := EuclideanSpace.tsum_eq_tsum_fourier_of_contDiff_hasCompactSupport
    (n := 2) (N := 3) (by decide) hg_cd hg_supp
  have hhas_fin2 : HasSum (fun m : Fin 2 → ℤ => 𝓕 g (EuclideanSpace.intPoint m))
      (∑' k : Fin 2 → ℤ, g (EuclideanSpace.intPoint k)) := by
    rw [hpoiss]
    exact hsum_F.hasSum
  let eqZ2 : (ℤ × ℤ) ≃ (Fin 2 → ℤ) :=
    { toFun := fun xy => ![xy.1, xy.2]
      invFun := fun v => (v 0, v 1)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun v => by ext i; fin_cases i <;> rfl }
  have hg_eval : ∀ xy : ℤ × ℤ,
      g (EuclideanSpace.intPoint (eqZ2 xy)) =
        ((Υ ((α₁ * (xy.1 : ℝ) + c₁) / X) * Υ ((α₂ * (xy.2 : ℝ) + c₂) / X) : ℝ) : ℂ) *
          eChar (β * ((f.A : ℝ) * (α₁ * (xy.1 : ℝ) + c₁) ^ 2 +
            2 * (f.B : ℝ) * (α₁ * (xy.1 : ℝ) + c₁) * (α₂ * (xy.2 : ℝ) + c₂) +
            (f.C : ℝ) * (α₂ * (xy.2 : ℝ) + c₂) ^ 2)) := by
    intro xy
    dsimp only [g]
    have h0 : (EuclideanSpace.intPoint (eqZ2 xy)) 0 = (xy.1 : ℝ) := by
      rw [EuclideanSpace.intPoint_apply]; rfl
    have h1 : (EuclideanSpace.intPoint (eqZ2 xy)) 1 = (xy.2 : ℝ) := by
      rw [EuclideanSpace.intPoint_apply]; rfl
    rw [h0, h1]
  have hhas_Z2 : HasSum (fun nm : ℤ × ℤ => 𝓕 g (EuclideanSpace.intPoint (eqZ2 nm)))
      (∑' xy : ℤ × ℤ, g (EuclideanSpace.intPoint (eqZ2 xy))) := by
    have h1 := eqZ2.hasSum_iff.mpr hhas_fin2
    rwa [← eqZ2.tsum_eq (fun k => g (EuclideanSpace.intPoint k))] at h1
  have hfin_supp : (Function.support fun xy : ℤ × ℤ => g (EuclideanSpace.intPoint (eqZ2 xy))).Finite := by
    refine ((Set.finite_Icc (-⌈B₁⌉) ⌈B₁⌉).prod (Set.finite_Icc (-⌈B₂⌉) ⌈B₂⌉)).subset ?_
    intro xy hxy
    rw [Function.mem_support, hg_eval xy] at hxy
    have hne : Υ ((α₁ * (xy.1 : ℝ) + c₁) / X) * Υ ((α₂ * (xy.2 : ℝ) + c₂) / X) ≠ 0 := by
      intro h0; apply hxy; rw [h0, Complex.ofReal_zero, zero_mul]
    have hb := hcoord_bound (xy.1 : ℝ) (xy.2 : ℝ) hne
    have h1 := abs_le.mp hb.1
    have h2 := abs_le.mp hb.2
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · have : (-(⌈B₁⌉ : ℤ) : ℝ) ≤ (xy.1 : ℝ) := by linarith [Int.le_ceil B₁]
      exact_mod_cast this
    · exact Int.le_ceil_iff.mpr (by linarith [Int.le_ceil B₁])
    · have : (-(⌈B₂⌉ : ℤ) : ℝ) ≤ (xy.2 : ℝ) := by linarith [Int.le_ceil B₂]
      exact_mod_cast this
    · exact Int.le_ceil_iff.mpr (by linarith [Int.le_ceil B₂])
  rw [tsum_eq_finsum hfin_supp] at hhas_Z2
  have hsum_eq : (∑ᶠ xy : ℤ × ℤ, g (EuclideanSpace.intPoint (eqZ2 xy))) =
      ∑ᶠ xy : ℤ × ℤ,
        ((Υ ((α₁ * (xy.1 : ℝ) + c₁) / X) * Υ ((α₂ * (xy.2 : ℝ) + c₂) / X) : ℝ) : ℂ) *
          eChar (β * ((f.A : ℝ) * (α₁ * (xy.1 : ℝ) + c₁) ^ 2 +
            2 * (f.B : ℝ) * (α₁ * (xy.1 : ℝ) + c₁) * (α₂ * (xy.2 : ℝ) + c₂) +
            (f.C : ℝ) * (α₂ * (xy.2 : ℝ) + c₂) ^ 2)) :=
    finsum_congr hg_eval
  rw [hsum_eq] at hhas_Z2
  have hfun_eq : (fun nm : ℤ × ℤ => 𝓕 g (EuclideanSpace.intPoint (eqZ2 nm))) =
      (fun nm : ℤ × ℤ =>
        (1 / ((α₁ : ℂ) * (α₂ : ℂ))) *
          eChar ((nm.1 : ℝ) * c₁ / α₁ + (nm.2 : ℝ) * c₂ / α₂) *
          Jf f Υ X β ((nm.1 : ℝ) / α₁) ((nm.2 : ℝ) / α₂)) := by
    ext nm
    exact hFg nm
  rwa [hfun_eq] at hhas_Z2

private theorem mul_sq_div_eq_u0_div_q0 {q u : ℕ} (hq : 1 ≤ q) (r z : ℤ) :
    eChar (((r : ℝ) / (q : ℝ)) * (((u : ℤ) ^ 2 * z : ℤ) : ℝ)) =
      eqChar (q0Val q u) (r * (u0Val q u : ℤ) * z) := by
  unfold eqChar
  congr 1
  have hg_pos : (0 : ℝ) < (Nat.gcd (u ^ 2) q : ℝ) := by
    exact_mod_cast Nat.gcd_pos_of_pos_right (u ^ 2) hq
  have hq0_pos : (0 : ℝ) < (q0Val q u : ℝ) := by
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (q0Val_pos (u := u) hq)
  have hq_eq : (q : ℝ) = (q0Val q u : ℝ) * (Nat.gcd (u ^ 2) q : ℝ) := by
    exact_mod_cast (Nat.div_mul_cancel (Nat.gcd_dvd_right (u ^ 2) q)).symm
  have hu_eq : ((u : ℝ) ^ 2) = (u0Val q u : ℝ) * (Nat.gcd (u ^ 2) q : ℝ) := by
    exact_mod_cast (Nat.div_mul_cancel (Nat.gcd_dvd_left (u ^ 2) q)).symm
  push_cast
  rw [hq_eq, hu_eq]
  field_simp [hg_pos.ne', hq0_pos.ne']

private def divModEquiv (q₀ : ℕ) (hq₀ : 1 ≤ q₀) : ℤ × Fin q₀ ≃ ℤ where
  toFun p := (q₀ : ℤ) * p.1 + (p.2.1 : ℤ)
  invFun a :=
    (a / (q₀ : ℤ),
      ⟨(a % (q₀ : ℤ)).toNat, by
        have hq0 : (0 : ℤ) < (q₀ : ℤ) := by omega
        have hnn : 0 ≤ a % (q₀ : ℤ) := Int.emod_nonneg a hq0.ne'
        have hlt : a % (q₀ : ℤ) < (q₀ : ℤ) := Int.emod_lt_of_pos a hq0
        omega⟩)
  left_inv := by
    rintro ⟨x, ⟨k, hk⟩⟩
    have hq0 : (0 : ℤ) < (q₀ : ℤ) := by omega
    have hk_nn : (0 : ℤ) ≤ (k : ℤ) := by omega
    have hk_lt : (k : ℤ) < (q₀ : ℤ) := by omega
    ext
    · dsimp only
      rw [Int.mul_add_ediv_left x (k : ℤ) hq0.ne', Int.ediv_eq_zero_of_lt hk_nn hk_lt, add_zero]
    · dsimp only
      rw [Int.mul_add_emod_self_left, Int.emod_eq_of_lt hk_nn hk_lt]
      omega
  right_inv := by
    intro a
    dsimp only
    have hq0 : (0 : ℤ) < (q₀ : ℤ) := by omega
    have hnn : 0 ≤ a % (q₀ : ℤ) := Int.emod_nonneg a hq0.ne'
    rw [Int.toNat_of_nonneg hnn, Int.mul_ediv_add_emod]

private theorem finsum_prod_mod_split {q₀ : ℕ} (hq₀ : 1 ≤ q₀)
    (F : ℤ × ℤ → ℂ) (hfin : (Function.support F).Finite) :
    (∑ᶠ xy : ℤ × ℤ, F xy) =
      ∑ k ∈ Finset.range q₀, ∑ l ∈ Finset.range q₀,
        ∑ᶠ xy : ℤ × ℤ, F ((q₀ : ℤ) * xy.1 + (k : ℤ), (q₀ : ℤ) * xy.2 + (l : ℤ)) := by
  let e1 := divModEquiv q₀ hq₀
  let φ : (Fin q₀ × Fin q₀) × (ℤ × ℤ) ≃ ℤ × ℤ :=
    { toFun := fun p => (e1 (p.2.1, p.1.1), e1 (p.2.2, p.1.2))
      invFun := fun xy => (((e1.symm xy.1).2, (e1.symm xy.2).2),
        ((e1.symm xy.1).1, (e1.symm xy.2).1))
      left_inv := fun ⟨⟨k, l⟩, ⟨x, y⟩⟩ => by
        dsimp only
        rw [e1.symm_apply_apply, e1.symm_apply_apply]
      right_inv := fun ⟨x, y⟩ => by
        ext
        · exact e1.right_inv x
        · exact e1.right_inv y }
  have hfin_φ : (Function.support (fun p => F (φ p))).Finite :=
    hfin.preimage φ.injective.injOn
  set box : Finset (ℤ × ℤ) := (hfin_φ.image Prod.snd).toFinset
  have hsupp_prod : Function.support (fun p => F (φ p)) ⊆
      (((Finset.univ : Finset (Fin q₀ × Fin q₀)) ×ˢ box : Finset _) : Set _) := by
    intro p hp
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, true_and,
      box, Set.Finite.mem_toFinset]
    exact ⟨p, hp, rfl⟩
  rw [← finsum_comp_equiv φ, finsum_eq_sum_of_support_subset _ hsupp_prod, Finset.sum_product]
  have hinner : ∀ kl : Fin q₀ × Fin q₀,
      (∑ xy ∈ box, F (φ (kl, xy))) = ∑ᶠ xy : ℤ × ℤ, F (φ (kl, xy)) := by
    intro kl
    symm
    refine finsum_eq_sum_of_support_subset _ fun xy hxy => ?_
    simp only [Finset.mem_coe, box, Set.Finite.mem_toFinset]
    exact ⟨(kl, xy), hxy, rfl⟩
  simp_rw [hinner, Fintype.sum_prod_type]
  have hφ_apply : ∀ (x y : Fin q₀) (xy : ℤ × ℤ),
      φ ((x, y), xy) = ((q₀ : ℤ) * xy.1 + (x.1 : ℤ), (q₀ : ℤ) * xy.2 + (y.1 : ℤ)) :=
    fun _ _ _ => rfl
  simp_rw [hφ_apply]
  rw [Fin.sum_univ_eq_sum_range
    (fun k => ∑ x_1 : Fin q₀, ∑ᶠ y : ℤ × ℤ,
      F ((q₀ : ℤ) * y.1 + (k : ℤ), (q₀ : ℤ) * y.2 + (x_1.1 : ℤ)))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fin.sum_univ_eq_sum_range
    (fun l => ∑ᶠ y : ℤ × ℤ, F ((q₀ : ℤ) * y.1 + (k : ℤ), (q₀ : ℤ) * y.2 + (l : ℤ)))]

private theorem finsum_dvd_reparam {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (G : ℤ × ℤ → ℂ) (hfin : (Function.support fun xy : ℤ × ℤ =>
      if (a : ℤ) ∣ xy.1 ∧ (b : ℤ) ∣ xy.2 then G xy else 0).Finite) :
    (∑ᶠ xy : ℤ × ℤ, if (a : ℤ) ∣ xy.1 ∧ (b : ℤ) ∣ xy.2 then G xy else 0) =
      ∑ᶠ xy : ℤ × ℤ, G ((a : ℤ) * xy.1, (b : ℤ) * xy.2) := by
  let ι : ℤ × ℤ → ℤ × ℤ := fun xy => ((a : ℤ) * xy.1, (b : ℤ) * xy.2)
  have hι_inj : Function.Injective ι := by
    intro p₁ p₂ h
    have ha0 : (a : ℤ) ≠ 0 := by omega
    have hb0 : (b : ℤ) ≠ 0 := by omega
    have h1 : (a : ℤ) * p₁.1 = (a : ℤ) * p₂.1 := congrArg Prod.fst h
    have h2 : (b : ℤ) * p₁.2 = (b : ℤ) * p₂.2 := congrArg Prod.snd h
    exact Prod.ext (mul_left_cancel₀ ha0 h1) (mul_left_cancel₀ hb0 h2)
  let H : ℤ × ℤ → ℂ := fun xy => if (a : ℤ) ∣ xy.1 ∧ (b : ℤ) ∣ xy.2 then G xy else 0
  have hH_comp : ∀ xy : ℤ × ℤ, H (ι xy) = G (ι xy) := by
    intro xy
    exact ite_eq_left_iff.mpr fun h => absurd ⟨dvd_mul_right _ _, dvd_mul_right _ _⟩ h
  have hfin' : (Function.support fun xy : ℤ × ℤ => G (ι xy)).Finite := by
    have hsub : Function.support (fun xy : ℤ × ℤ => G (ι xy)) ⊆ ι ⁻¹' (Function.support H) := by
      intro xy hxy
      rw [Set.mem_preimage, Function.mem_support, hH_comp xy]
      exact hxy
    exact (hfin.preimage hι_inj.injOn).subset hsub
  change (∑ᶠ xy : ℤ × ℤ, H xy) = ∑ᶠ xy : ℤ × ℤ, G (ι xy)
  set s : Finset (ℤ × ℤ) := hfin'.toFinset
  have hsubH : Function.support H ⊆ ((s.image ι : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := by
    intro xy hxy
    rw [Function.mem_support] at hxy
    have hd : (a : ℤ) ∣ xy.1 ∧ (b : ℤ) ∣ xy.2 := by
      by_contra hnd
      exact hxy (ite_eq_right_iff.mpr (fun h => absurd h hnd))
    rcases hd with ⟨⟨x', hx'⟩, ⟨y', hy'⟩⟩
    have hxy_eq : ι (x', y') = xy := Prod.ext hx'.symm hy'.symm
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨(x', y'), ?_, hxy_eq⟩
    rw [Set.Finite.mem_toFinset, Function.mem_support]
    intro h0
    apply hxy
    rw [← hxy_eq, hH_comp, h0]
  rw [finsum_eq_sum_of_support_subset _ hsubH, Finset.sum_image (fun _ _ _ _ h => hι_inj h),
    finsum_eq_sum _ hfin']
  exact Finset.sum_congr rfl fun xy _ => hH_comp xy

private theorem mul_finsum_complex (c : ℂ) (F : ℤ × ℤ → ℂ)
    (hfin : (Function.support F).Finite) :
    c * ∑ᶠ a : ℤ × ℤ, F a = ∑ᶠ a : ℤ × ℤ, c * F a := by
  have hsub : Function.support (fun a => c * F a) ⊆ (hfin.toFinset : Set (ℤ × ℤ)) := by
    intro a ha
    rw [Finset.mem_coe, Set.Finite.mem_toFinset, Function.mem_support]
    intro h0
    apply ha
    dsimp only
    rw [h0, mul_zero]
  rw [finsum_eq_sum _ hfin, finsum_eq_sum_of_support_subset _ hsub, Finset.mul_sum]

private theorem support_Rfu_finite_aux (f : Sec5b.BinaryQuadForm) (Υ : Sec3.SmoothWeight)
    {X : ℝ} (hX : 0 < X) (u : ℕ) (θ : ℝ) :
    (Function.support fun xy : ℤ × ℤ =>
      if (u : ℤ) ∣ 2 * xy.1 ∧ (u : ℤ) ∣ xy.2 then
        ((Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) : ℝ) : ℂ) *
          eChar (θ * (f.eval (2 * xy.1) xy.2 : ℝ))
      else 0).Finite := by
  refine ((Set.finite_Icc (0 : ℤ) ⌈2 * X⌉).prod (Set.finite_Icc (0 : ℤ) ⌈2 * X⌉)).subset ?_
  intro xy hxy
  rw [Function.mem_support] at hxy
  have hne : Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) ≠ 0 := by
    intro h0; apply hxy; split_ifs <;> simp [h0]
  have h1 : 2 * (xy.1 : ℝ) / X ∈ Set.Icc (1 : ℝ) 2 :=
    Υ.tsupport_subset (subset_tsupport _ (left_ne_zero_of_mul hne))
  have h2 : (xy.2 : ℝ) / X ∈ Set.Icc (1 : ℝ) 2 :=
    Υ.tsupport_subset (subset_tsupport _ (right_ne_zero_of_mul hne))
  have hx1 : (0 : ℝ) ≤ (xy.1 : ℝ) := by linarith [(le_div_iff₀ hX).mp h1.1]
  have hx2 : (xy.1 : ℝ) ≤ 2 * X := by linarith [(div_le_iff₀ hX).mp h1.2]
  have hy1 : (0 : ℝ) ≤ (xy.2 : ℝ) := by linarith [(le_div_iff₀ hX).mp h2.1]
  have hy2 : (xy.2 : ℝ) ≤ 2 * X := by linarith [(div_le_iff₀ hX).mp h2.2]
  exact ⟨⟨by exact_mod_cast hx1, Int.le_ceil_iff.mpr (by linarith [Int.le_ceil (2 * X)])⟩,
    ⟨by exact_mod_cast hy1, Int.le_ceil_iff.mpr (by linarith [Int.le_ceil (2 * X)])⟩⟩

private theorem support_scaled_finite (Υ : Sec3.SmoothWeight)
    {X a b : ℝ} (hX : 0 < X) (ha : 0 < a) (hb : 0 < b) (h : ℤ × ℤ → ℂ) :
    (Function.support fun xy : ℤ × ℤ =>
      ((Υ (a * (xy.1 : ℝ) / X) * Υ (b * (xy.2 : ℝ) / X) : ℝ) : ℂ) * h xy).Finite := by
  refine ((Set.finite_Icc (0 : ℤ) ⌈2 * X / a⌉).prod (Set.finite_Icc (0 : ℤ) ⌈2 * X / b⌉)).subset ?_
  intro xy hxy
  rw [Function.mem_support] at hxy
  have hne : Υ (a * (xy.1 : ℝ) / X) * Υ (b * (xy.2 : ℝ) / X) ≠ 0 := by
    intro h0; apply hxy; rw [h0, Complex.ofReal_zero, zero_mul]
  have h1 : a * (xy.1 : ℝ) / X ∈ Set.Icc (1 : ℝ) 2 :=
    Υ.tsupport_subset (subset_tsupport _ (left_ne_zero_of_mul hne))
  have h2 : b * (xy.2 : ℝ) / X ∈ Set.Icc (1 : ℝ) 2 :=
    Υ.tsupport_subset (subset_tsupport _ (right_ne_zero_of_mul hne))
  have hx1 : (0 : ℝ) ≤ (xy.1 : ℝ) := by
    have : a * (xy.1 : ℝ) ≥ X := by linarith [(le_div_iff₀ hX).mp h1.1]
    nlinarith
  have hx2 : (xy.1 : ℝ) ≤ 2 * X / a := by
    rw [le_div_iff₀ ha]
    linarith [(div_le_iff₀ hX).mp h1.2]
  have hy1 : (0 : ℝ) ≤ (xy.2 : ℝ) := by
    have : b * (xy.2 : ℝ) ≥ X := by linarith [(le_div_iff₀ hX).mp h2.1]
    nlinarith
  have hy2 : (xy.2 : ℝ) ≤ 2 * X / b := by
    rw [le_div_iff₀ hb]
    linarith [(div_le_iff₀ hX).mp h2.2]
  exact ⟨⟨by exact_mod_cast hx1, Int.le_ceil_iff.mpr (by linarith [Int.le_ceil (2 * X / a)])⟩,
    ⟨by exact_mod_cast hy1, Int.le_ceil_iff.mpr (by linarith [Int.le_ceil (2 * X / b)])⟩⟩

end PoissonHelpers

/-- Paper: §7, Lemma 7.1, eq. (7.4), p. 41; cited in §8, p. 43 (even-$u$ Poisson summation).
For even $u \ge 1$, $q \ge 1$, and $X > 0$:
$$\widehat{\mathcal{R}}_{f, u}\!\left(\frac{r}{q} + \beta\right) = \frac{1}{u^2}
\sum_{n, m \in \mathbb{Z}} \mathcal{J}_f\!\left(X, \beta; \frac{n}{u q_0}, \frac{m}{u q_0}\right)
\mathcal{S}_f(q_0, r u_0; n, m).$$ -/
theorem Rfu_hat_poisson_even (f : Sec5b.BinaryQuadForm) (Υ : Sec3.SmoothWeight)
    {X : ℝ} (hX : 0 < X) {u q : ℕ} (hu : 1 ≤ u) (heven : Even u) (hq : 1 ≤ q)
    (r : ℤ) (β : ℝ) :
    HasSum (fun nm : ℤ × ℤ =>
      (1 / ((u : ℂ) ^ 2)) *
        Jf f Υ X β ((nm.1 : ℝ) / ((u : ℝ) * (q0Val q u : ℝ)))
          ((nm.2 : ℝ) / ((u : ℝ) * (q0Val q u : ℝ))) *
        Sec5b.Sf f (q0Val q u) (r * (u0Val q u : ℤ)) nm.1 nm.2)
      (Rfu_hat f Υ X u ((r : ℝ) / q + β)) := by
  rcases heven with ⟨u', hu_eq⟩
  have hu' : 1 ≤ u' := by omega
  set q₀ : ℕ := q0Val q u
  set u₀ : ℕ := u0Val q u
  have hq₀ : 1 ≤ q₀ := q0Val_pos hq
  have hu_posR : (0 : ℝ) < (u : ℝ) := by positivity
  have hq₀_posR : (0 : ℝ) < (q₀ : ℝ) := by positivity
  have huq₀_pos : (0 : ℝ) < (u : ℝ) * (q₀ : ℝ) := mul_pos hu_posR hq₀_posR
  -- Step 1: reparametrize Rfu_hat for even u
  have hdvd_iff : ∀ xy : ℤ × ℤ,
      ((u : ℤ) ∣ 2 * xy.1 ∧ (u : ℤ) ∣ xy.2) ↔ ((u' : ℤ) ∣ xy.1 ∧ (u : ℤ) ∣ xy.2) := by
    intro xy
    have hu2 : (u : ℤ) = 2 * (u' : ℤ) := by omega
    rw [hu2]
    exact ⟨fun ⟨h1, h2⟩ => ⟨(mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)).mp h1, h2⟩,
      fun ⟨h1, h2⟩ => ⟨mul_dvd_mul_left 2 h1, h2⟩⟩
  have hRfu_reparam : Rfu_hat f Υ X u ((r : ℝ) / q + β) =
      ∑ᶠ xy : ℤ × ℤ,
        ((Υ ((u : ℝ) * (xy.1 : ℝ) / X) * Υ ((u : ℝ) * (xy.2 : ℝ) / X) : ℝ) : ℂ) *
          eChar (((r : ℝ) / q + β) * (f.eval ((u : ℤ) * xy.1) ((u : ℤ) * xy.2) : ℝ)) := by
    unfold Rfu_hat
    have hcongr : (∑ᶠ xy : ℤ × ℤ,
        if (u : ℤ) ∣ 2 * xy.1 ∧ (u : ℤ) ∣ xy.2 then
          ((Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) : ℝ) : ℂ) *
            eChar (((r : ℝ) / q + β) * (f.eval (2 * xy.1) xy.2 : ℝ))
        else 0) =
      ∑ᶠ xy : ℤ × ℤ,
        if (u' : ℤ) ∣ xy.1 ∧ (u : ℤ) ∣ xy.2 then
          ((Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) : ℝ) : ℂ) *
            eChar (((r : ℝ) / q + β) * (f.eval (2 * xy.1) xy.2 : ℝ))
        else 0 := by
      refine finsum_congr fun xy => ?_
      simp only [hdvd_iff xy]
    rw [hcongr]
    have hfin := support_Rfu_finite_aux f Υ hX u ((r : ℝ) / q + β)
    have hfin' : (Function.support fun xy : ℤ × ℤ =>
        if (u' : ℤ) ∣ xy.1 ∧ (u : ℤ) ∣ xy.2 then
          ((Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) : ℝ) : ℂ) *
            eChar (((r : ℝ) / q + β) * (f.eval (2 * xy.1) xy.2 : ℝ))
        else 0).Finite := by
      convert hfin using 2
      ext xy
      simp only [hdvd_iff xy]
    rw [finsum_dvd_reparam hu' hu _ hfin']
    refine finsum_congr fun xy => ?_
    have h2u'Z : 2 * ((u' : ℤ) * xy.1) = (u : ℤ) * xy.1 := by
      rw [hu_eq]; push_cast; ring
    have hmul : 2 * ((u' : ℝ) * (xy.1 : ℝ)) = (u : ℝ) * (xy.1 : ℝ) := by
      rw [hu_eq]; push_cast; ring
    simp only [Int.cast_mul, Int.cast_natCast, h2u'Z, hmul]
  -- Step 2: split by residue classes mod q₀
  have hfin_reparam : (Function.support fun xy : ℤ × ℤ =>
      ((Υ ((u : ℝ) * (xy.1 : ℝ) / X) * Υ ((u : ℝ) * (xy.2 : ℝ) / X) : ℝ) : ℂ) *
        eChar (((r : ℝ) / q + β) * (f.eval ((u : ℤ) * xy.1) ((u : ℤ) * xy.2) : ℝ))).Finite :=
    support_scaled_finite Υ hX hu_posR hu_posR _
  rw [hRfu_reparam, finsum_prod_mod_split hq₀ _ hfin_reparam]
  -- Step 3: for each (k, l), apply hasSum_poisson_2d_affine
  have hterm_hasSum : ∀ k ∈ Finset.range q₀, ∀ l ∈ Finset.range q₀,
      HasSum
        (fun nm : ℤ × ℤ =>
          eqChar q₀ (r * (u₀ : ℤ) * f.eval (k : ℤ) (l : ℤ)) *
            ((1 / ((((u : ℝ) * (q₀ : ℝ) : ℝ) : ℂ) * (((u : ℝ) * (q₀ : ℝ) : ℝ) : ℂ))) *
              eChar ((nm.1 : ℝ) * ((u : ℝ) * (k : ℝ)) / ((u : ℝ) * (q₀ : ℝ)) +
                (nm.2 : ℝ) * ((u : ℝ) * (l : ℝ)) / ((u : ℝ) * (q₀ : ℝ))) *
              Jf f Υ X β ((nm.1 : ℝ) / ((u : ℝ) * (q₀ : ℝ)))
                ((nm.2 : ℝ) / ((u : ℝ) * (q₀ : ℝ)))))
        (∑ᶠ xy : ℤ × ℤ,
          ((Υ ((u : ℝ) * (((q₀ : ℤ) * xy.1 + (k : ℤ) : ℤ) : ℝ) / X) *
            Υ ((u : ℝ) * (((q₀ : ℤ) * xy.2 + (l : ℤ) : ℤ) : ℝ) / X) : ℝ) : ℂ) *
            eChar (((r : ℝ) / q + β) *
              (f.eval ((u : ℤ) * ((q₀ : ℤ) * xy.1 + (k : ℤ)))
                ((u : ℤ) * ((q₀ : ℤ) * xy.2 + (l : ℤ))) : ℝ))) := by
    intro k _ l _
    have hpoiss := (hasSum_poisson_2d_affine f Υ hX β huq₀_pos huq₀_pos
      ((u : ℝ) * (k : ℝ)) ((u : ℝ) * (l : ℝ))).mul_left
      (eqChar q₀ (r * (u₀ : ℤ) * f.eval (k : ℤ) (l : ℤ)))
    have htarget :
        eqChar q₀ (r * (u₀ : ℤ) * f.eval (k : ℤ) (l : ℤ)) *
          (∑ᶠ xy : ℤ × ℤ,
            ((Υ (((u : ℝ) * (q₀ : ℝ) * (xy.1 : ℝ) + (u : ℝ) * (k : ℝ)) / X) *
              Υ (((u : ℝ) * (q₀ : ℝ) * (xy.2 : ℝ) + (u : ℝ) * (l : ℝ)) / X) : ℝ) : ℂ) *
              eChar (β * ((f.A : ℝ) * ((u : ℝ) * (q₀ : ℝ) * (xy.1 : ℝ) + (u : ℝ) * (k : ℝ)) ^ 2 +
                2 * (f.B : ℝ) * ((u : ℝ) * (q₀ : ℝ) * (xy.1 : ℝ) + (u : ℝ) * (k : ℝ)) *
                  ((u : ℝ) * (q₀ : ℝ) * (xy.2 : ℝ) + (u : ℝ) * (l : ℝ)) +
                (f.C : ℝ) * ((u : ℝ) * (q₀ : ℝ) * (xy.2 : ℝ) + (u : ℝ) * (l : ℝ)) ^ 2))) =
        ∑ᶠ xy : ℤ × ℤ,
          ((Υ ((u : ℝ) * (((q₀ : ℤ) * xy.1 + (k : ℤ) : ℤ) : ℝ) / X) *
            Υ ((u : ℝ) * (((q₀ : ℤ) * xy.2 + (l : ℤ) : ℤ) : ℝ) / X) : ℝ) : ℂ) *
            eChar (((r : ℝ) / q + β) *
              (f.eval ((u : ℤ) * ((q₀ : ℤ) * xy.1 + (k : ℤ)))
                ((u : ℤ) * ((q₀ : ℤ) * xy.2 + (l : ℤ))) : ℝ)) := by
      have hfin_kl : (Function.support fun xy : ℤ × ℤ =>
          ((Υ (((u : ℝ) * (q₀ : ℝ) * (xy.1 : ℝ) + (u : ℝ) * (k : ℝ)) / X) *
            Υ (((u : ℝ) * (q₀ : ℝ) * (xy.2 : ℝ) + (u : ℝ) * (l : ℝ)) / X) : ℝ) : ℂ) *
            eChar (β * ((f.A : ℝ) * ((u : ℝ) * (q₀ : ℝ) * (xy.1 : ℝ) + (u : ℝ) * (k : ℝ)) ^ 2 +
              2 * (f.B : ℝ) * ((u : ℝ) * (q₀ : ℝ) * (xy.1 : ℝ) + (u : ℝ) * (k : ℝ)) *
                ((u : ℝ) * (q₀ : ℝ) * (xy.2 : ℝ) + (u : ℝ) * (l : ℝ)) +
              (f.C : ℝ) * ((u : ℝ) * (q₀ : ℝ) * (xy.2 : ℝ) + (u : ℝ) * (l : ℝ)) ^ 2))).Finite := by
        have hinj : Function.Injective (fun xy : ℤ × ℤ => ((q₀ : ℤ) * xy.1 + (k : ℤ), (q₀ : ℤ) * xy.2 + (l : ℤ))) := by
          intro p₁ p₂ h
          have hq0ne : (q₀ : ℤ) ≠ 0 := by omega
          exact Prod.ext (mul_left_cancel₀ hq0ne (add_right_cancel (congrArg Prod.fst h)))
            (mul_left_cancel₀ hq0ne (add_right_cancel (congrArg Prod.snd h)))
        refine (hfin_reparam.preimage hinj.injOn).subset fun xy hxy => ?_
        rw [Set.mem_preimage, Function.mem_support]
        rw [Function.mem_support] at hxy
        intro h0
        apply hxy
        have harg1 : (u : ℝ) * (q₀ : ℝ) * (xy.1 : ℝ) + (u : ℝ) * (k : ℝ) =
            (u : ℝ) * (((q₀ : ℤ) * xy.1 + (k : ℤ) : ℤ) : ℝ) := by push_cast; ring
        have harg2 : (u : ℝ) * (q₀ : ℝ) * (xy.2 : ℝ) + (u : ℝ) * (l : ℝ) =
            (u : ℝ) * (((q₀ : ℤ) * xy.2 + (l : ℤ) : ℤ) : ℝ) := by push_cast; ring
        have he_ne : eChar (((r : ℝ) / q + β) *
            (f.eval ((u : ℤ) * ((q₀ : ℤ) * xy.1 + (k : ℤ)))
              ((u : ℤ) * ((q₀ : ℤ) * xy.2 + (l : ℤ))) : ℝ)) ≠ 0 := Complex.exp_ne_zero _
        have hΥ0 : ((Υ ((u : ℝ) * (((q₀ : ℤ) * xy.1 + (k : ℤ) : ℤ) : ℝ) / X) *
            Υ ((u : ℝ) * (((q₀ : ℤ) * xy.2 + (l : ℤ) : ℤ) : ℝ) / X) : ℝ) : ℂ) = 0 :=
          (mul_eq_zero.mp h0).resolve_right he_ne
        rw [harg1, harg2, hΥ0, zero_mul]
      rw [mul_finsum_complex _ _ hfin_kl]
      refine finsum_congr fun xy => ?_
      have harg1 : (u : ℝ) * (q₀ : ℝ) * (xy.1 : ℝ) + (u : ℝ) * (k : ℝ) =
          (u : ℝ) * (((q₀ : ℤ) * xy.1 + (k : ℤ) : ℤ) : ℝ) := by push_cast; ring
      have harg2 : (u : ℝ) * (q₀ : ℝ) * (xy.2 : ℝ) + (u : ℝ) * (l : ℝ) =
          (u : ℝ) * (((q₀ : ℤ) * xy.2 + (l : ℤ) : ℤ) : ℝ) := by push_cast; ring
      rw [harg1, harg2, ← mul_assoc, mul_comm (eqChar q₀ _), mul_assoc]
      congr 1
      have hphase_split :
          eChar (((r : ℝ) / q + β) *
            (f.eval ((u : ℤ) * ((q₀ : ℤ) * xy.1 + (k : ℤ)))
              ((u : ℤ) * ((q₀ : ℤ) * xy.2 + (l : ℤ))) : ℝ)) =
          eChar (((r : ℝ) / q) *
            (f.eval ((u : ℤ) * ((q₀ : ℤ) * xy.1 + (k : ℤ)))
              ((u : ℤ) * ((q₀ : ℤ) * xy.2 + (l : ℤ))) : ℝ)) *
          eChar (β *
            (f.eval ((u : ℤ) * ((q₀ : ℤ) * xy.1 + (k : ℤ)))
              ((u : ℤ) * ((q₀ : ℤ) * xy.2 + (l : ℤ))) : ℝ)) := by
        rw [← eChar_add]; congr 1; ring
      rw [hphase_split]
      congr 1
      · rw [binaryQuadForm_eval_scale, mul_sq_div_eq_u0_div_q0 hq]
        symm
        refine eqChar_eq_of_dvd hq₀ ?_
        have hf_dvd := binaryQuadForm_eval_mod f
          (q := (q₀ : ℤ)) (x₁ := (q₀ : ℤ) * xy.1 + (k : ℤ)) (x₂ := (k : ℤ))
          (y₁ := (q₀ : ℤ) * xy.2 + (l : ℤ)) (y₂ := (l : ℤ))
          ⟨xy.1, by ring⟩ ⟨xy.2, by ring⟩
        have hdiff : r * (u₀ : ℤ) * f.eval ((q₀ : ℤ) * xy.1 + (k : ℤ)) ((q₀ : ℤ) * xy.2 + (l : ℤ)) -
            r * (u₀ : ℤ) * f.eval (k : ℤ) (l : ℤ) =
            (r * (u₀ : ℤ)) * (f.eval ((q₀ : ℤ) * xy.1 + (k : ℤ)) ((q₀ : ℤ) * xy.2 + (l : ℤ)) -
              f.eval (k : ℤ) (l : ℤ)) := by ring
        rw [hdiff]
        exact dvd_mul_of_dvd_right hf_dvd _
      · congr 2
        unfold Sec5b.BinaryQuadForm.eval
        push_cast
        ring
    rwa [htarget] at hpoiss
  have hsum_all := hasSum_sum fun k hk => hasSum_sum fun l hl => hterm_hasSum k hk l hl
  refine hsum_all.congr_fun fun nm => ?_
  unfold Sec5b.Sf
  have hterm_eq : ∀ k l : ℕ,
      eqChar q₀ (r * (u₀ : ℤ) * f.eval (k : ℤ) (l : ℤ)) *
        ((1 / ((((u : ℝ) * (q₀ : ℝ) : ℝ) : ℂ) * (((u : ℝ) * (q₀ : ℝ) : ℝ) : ℂ))) *
          eChar ((nm.1 : ℝ) * ((u : ℝ) * (k : ℝ)) / ((u : ℝ) * (q₀ : ℝ)) +
            (nm.2 : ℝ) * ((u : ℝ) * (l : ℝ)) / ((u : ℝ) * (q₀ : ℝ))) *
          Jf f Υ X β ((nm.1 : ℝ) / ((u : ℝ) * (q₀ : ℝ)))
            ((nm.2 : ℝ) / ((u : ℝ) * (q₀ : ℝ)))) =
      (1 / ((u : ℂ) ^ 2)) *
        Jf f Υ X β ((nm.1 : ℝ) / ((u : ℝ) * (q₀ : ℝ)))
          ((nm.2 : ℝ) / ((u : ℝ) * (q₀ : ℝ))) *
        ((1 / ((q₀ : ℂ) ^ 2)) *
          eqChar q₀ (r * (u₀ : ℤ) * f.eval (k : ℤ) (l : ℤ) + nm.1 * (k : ℤ) + nm.2 * (l : ℤ))) := by
    intro k l
    have hphase_kl :
        eChar ((nm.1 : ℝ) * ((u : ℝ) * (k : ℝ)) / ((u : ℝ) * (q₀ : ℝ)) +
          (nm.2 : ℝ) * ((u : ℝ) * (l : ℝ)) / ((u : ℝ) * (q₀ : ℝ))) =
        eqChar q₀ (nm.1 * (k : ℤ) + nm.2 * (l : ℤ)) := by
      unfold eqChar
      congr 1
      push_cast
      field_simp [hu_posR.ne', hq₀_posR.ne']
    rw [hphase_kl]
    have hcombine :
        eqChar q₀ (r * (u₀ : ℤ) * f.eval (k : ℤ) (l : ℤ)) *
          eqChar q₀ (nm.1 * (k : ℤ) + nm.2 * (l : ℤ)) =
        eqChar q₀ (r * (u₀ : ℤ) * f.eval (k : ℤ) (l : ℤ) + nm.1 * (k : ℤ) + nm.2 * (l : ℤ)) := by
      rw [← eqChar_add]; congr 1; ring
    have h1 : (1 / ((((u : ℝ) * (q₀ : ℝ) : ℝ) : ℂ) * (((u : ℝ) * (q₀ : ℝ) : ℝ) : ℂ))) =
        (1 / ((u : ℂ) ^ 2)) * (1 / ((q₀ : ℂ) ^ 2)) := by
      push_cast; ring
    rw [h1]
    calc eqChar q₀ (r * (u₀ : ℤ) * f.eval (k : ℤ) (l : ℤ)) *
          ((1 / (u : ℂ) ^ 2) * (1 / (q₀ : ℂ) ^ 2) *
            eqChar q₀ (nm.1 * (k : ℤ) + nm.2 * (l : ℤ)) *
            Jf f Υ X β ((nm.1 : ℝ) / ((u : ℝ) * (q₀ : ℝ)))
              ((nm.2 : ℝ) / ((u : ℝ) * (q₀ : ℝ))))
        = (1 / (u : ℂ) ^ 2) *
            Jf f Υ X β ((nm.1 : ℝ) / ((u : ℝ) * (q₀ : ℝ)))
              ((nm.2 : ℝ) / ((u : ℝ) * (q₀ : ℝ))) *
            ((1 / (q₀ : ℂ) ^ 2) *
              (eqChar q₀ (r * (u₀ : ℤ) * f.eval (k : ℤ) (l : ℤ)) *
                eqChar q₀ (nm.1 * (k : ℤ) + nm.2 * (l : ℤ)))) := by ring
      _ = _ := by rw [hcombine]
  simp_rw [hterm_eq, ← Finset.mul_sum]

/-- Paper: §7, p. 40 & Lemma 7.1, eq. (7.4), p. 41; used in §8, pp. 43–45 (odd-$u$ Poisson
summation). For odd $u \ge 1$, $q \ge 1$, and $X > 0$:
$$\widehat{\mathcal{R}}_{f, u}\!\left(\frac{r}{q} + \beta\right) = \frac{1}{2 u^2}
\sum_{n, m \in \mathbb{Z}} \mathcal{J}_f\!\left(X, \beta; \frac{n}{2 u q_0}, \frac{m}{u q_0}\right)
\mathcal{S}_{f, 2}(q_0, r u_0; n, m).$$ -/
theorem Rfu_hat_poisson_odd (f : Sec5b.BinaryQuadForm) (Υ : Sec3.SmoothWeight)
    {X : ℝ} (hX : 0 < X) {u q : ℕ} (hu : 1 ≤ u) (hodd : Odd u) (hq : 1 ≤ q)
    (r : ℤ) (β : ℝ) :
    HasSum (fun nm : ℤ × ℤ =>
      (1 / (2 * (u : ℂ) ^ 2)) *
        Jf f Υ X β ((nm.1 : ℝ) / (2 * (u : ℝ) * (q0Val q u : ℝ)))
          ((nm.2 : ℝ) / ((u : ℝ) * (q0Val q u : ℝ))) *
        Sf2 f (q0Val q u) (r * (u0Val q u : ℤ)) nm.1 nm.2)
      (Rfu_hat f Υ X u ((r : ℝ) / q + β)) := by
  rcases hodd with ⟨u', hu_eq⟩
  set q₀ : ℕ := q0Val q u
  set u₀ : ℕ := u0Val q u
  have hq₀ : 1 ≤ q₀ := q0Val_pos hq
  have hu_posR : (0 : ℝ) < (u : ℝ) := by positivity
  have h2u_posR : (0 : ℝ) < 2 * (u : ℝ) := by positivity
  have hq₀_posR : (0 : ℝ) < (q₀ : ℝ) := by positivity
  have huq₀_pos : (0 : ℝ) < (u : ℝ) * (q₀ : ℝ) := mul_pos hu_posR hq₀_posR
  have h2uq₀_pos : (0 : ℝ) < 2 * (u : ℝ) * (q₀ : ℝ) := by positivity
  -- Step 1: reparametrize Rfu_hat for odd u
  have hdvd_iff : ∀ xy : ℤ × ℤ,
      ((u : ℤ) ∣ 2 * xy.1 ∧ (u : ℤ) ∣ xy.2) ↔ ((u : ℤ) ∣ xy.1 ∧ (u : ℤ) ∣ xy.2) := by
    intro xy
    refine ⟨fun ⟨h1, h2⟩ => ⟨?_, h2⟩, fun ⟨h1, h2⟩ => ⟨dvd_mul_of_dvd_right h1 2, h2⟩⟩
    rcases h1 with ⟨t, ht⟩
    refine ⟨xy.1 - (u' : ℤ) * t, ?_⟩
    have huZ : (u : ℤ) = 2 * (u' : ℤ) + 1 := by omega
    calc xy.1 = ((u : ℤ) - 2 * (u' : ℤ)) * xy.1 := by rw [huZ]; ring
      _ = (u : ℤ) * xy.1 - (u' : ℤ) * (2 * xy.1) := by ring
      _ = (u : ℤ) * xy.1 - (u' : ℤ) * ((u : ℤ) * t) := by rw [ht]
      _ = (u : ℤ) * (xy.1 - (u' : ℤ) * t) := by ring
  have hRfu_reparam : Rfu_hat f Υ X u ((r : ℝ) / q + β) =
      ∑ᶠ xy : ℤ × ℤ,
        ((Υ (2 * (u : ℝ) * (xy.1 : ℝ) / X) * Υ ((u : ℝ) * (xy.2 : ℝ) / X) : ℝ) : ℂ) *
          eChar (((r : ℝ) / q + β) * (f.eval (2 * ((u : ℤ) * xy.1)) ((u : ℤ) * xy.2) : ℝ)) := by
    unfold Rfu_hat
    have hcongr : (∑ᶠ xy : ℤ × ℤ,
        if (u : ℤ) ∣ 2 * xy.1 ∧ (u : ℤ) ∣ xy.2 then
          ((Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) : ℝ) : ℂ) *
            eChar (((r : ℝ) / q + β) * (f.eval (2 * xy.1) xy.2 : ℝ))
        else 0) =
      ∑ᶠ xy : ℤ × ℤ,
        if (u : ℤ) ∣ xy.1 ∧ (u : ℤ) ∣ xy.2 then
          ((Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) : ℝ) : ℂ) *
            eChar (((r : ℝ) / q + β) * (f.eval (2 * xy.1) xy.2 : ℝ))
        else 0 := by
      refine finsum_congr fun xy => ?_
      simp only [hdvd_iff xy]
    rw [hcongr]
    have hfin := support_Rfu_finite_aux f Υ hX u ((r : ℝ) / q + β)
    have hfin' : (Function.support fun xy : ℤ × ℤ =>
        if (u : ℤ) ∣ xy.1 ∧ (u : ℤ) ∣ xy.2 then
          ((Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) : ℝ) : ℂ) *
            eChar (((r : ℝ) / q + β) * (f.eval (2 * xy.1) xy.2 : ℝ))
        else 0).Finite := by
      convert hfin using 2
      ext xy
      simp only [hdvd_iff xy]
    rw [finsum_dvd_reparam hu hu _ hfin']
    refine finsum_congr fun xy => ?_
    simp only [Int.cast_mul, Int.cast_natCast, mul_assoc]
  -- Step 2: split by residue classes mod q₀
  have hfin_reparam : (Function.support fun xy : ℤ × ℤ =>
      ((Υ (2 * (u : ℝ) * (xy.1 : ℝ) / X) * Υ ((u : ℝ) * (xy.2 : ℝ) / X) : ℝ) : ℂ) *
        eChar (((r : ℝ) / q + β) * (f.eval (2 * ((u : ℤ) * xy.1)) ((u : ℤ) * xy.2) : ℝ))).Finite :=
    support_scaled_finite Υ hX h2u_posR hu_posR _
  rw [hRfu_reparam, finsum_prod_mod_split hq₀ _ hfin_reparam]
  -- Step 3: for each (k, l), apply hasSum_poisson_2d_affine
  have hterm_hasSum : ∀ k ∈ Finset.range q₀, ∀ l ∈ Finset.range q₀,
      HasSum
        (fun nm : ℤ × ℤ =>
          eqChar q₀ (r * (u₀ : ℤ) * f.eval (2 * (k : ℤ)) (l : ℤ)) *
            ((1 / ((((2 * (u : ℝ) * (q₀ : ℝ) : ℝ) : ℂ) * (((u : ℝ) * (q₀ : ℝ) : ℝ) : ℂ)))) *
              eChar ((nm.1 : ℝ) * (2 * (u : ℝ) * (k : ℝ)) / (2 * (u : ℝ) * (q₀ : ℝ)) +
                (nm.2 : ℝ) * ((u : ℝ) * (l : ℝ)) / ((u : ℝ) * (q₀ : ℝ))) *
              Jf f Υ X β ((nm.1 : ℝ) / (2 * (u : ℝ) * (q₀ : ℝ)))
                ((nm.2 : ℝ) / ((u : ℝ) * (q₀ : ℝ)))))
        (∑ᶠ xy : ℤ × ℤ,
          ((Υ (2 * (u : ℝ) * (((q₀ : ℤ) * xy.1 + (k : ℤ) : ℤ) : ℝ) / X) *
            Υ ((u : ℝ) * (((q₀ : ℤ) * xy.2 + (l : ℤ) : ℤ) : ℝ) / X) : ℝ) : ℂ) *
            eChar (((r : ℝ) / q + β) *
              (f.eval (2 * ((u : ℤ) * ((q₀ : ℤ) * xy.1 + (k : ℤ))))
                ((u : ℤ) * ((q₀ : ℤ) * xy.2 + (l : ℤ))) : ℝ))) := by
    intro k _ l _
    have hpoiss := (hasSum_poisson_2d_affine f Υ hX β h2uq₀_pos huq₀_pos
      (2 * (u : ℝ) * (k : ℝ)) ((u : ℝ) * (l : ℝ))).mul_left
      (eqChar q₀ (r * (u₀ : ℤ) * f.eval (2 * (k : ℤ)) (l : ℤ)))
    have htarget :
        eqChar q₀ (r * (u₀ : ℤ) * f.eval (2 * (k : ℤ)) (l : ℤ)) *
          (∑ᶠ xy : ℤ × ℤ,
            ((Υ ((2 * (u : ℝ) * (q₀ : ℝ) * (xy.1 : ℝ) + 2 * (u : ℝ) * (k : ℝ)) / X) *
              Υ (((u : ℝ) * (q₀ : ℝ) * (xy.2 : ℝ) + (u : ℝ) * (l : ℝ)) / X) : ℝ) : ℂ) *
              eChar (β * ((f.A : ℝ) * (2 * (u : ℝ) * (q₀ : ℝ) * (xy.1 : ℝ) + 2 * (u : ℝ) * (k : ℝ)) ^ 2 +
                2 * (f.B : ℝ) * (2 * (u : ℝ) * (q₀ : ℝ) * (xy.1 : ℝ) + 2 * (u : ℝ) * (k : ℝ)) *
                  ((u : ℝ) * (q₀ : ℝ) * (xy.2 : ℝ) + (u : ℝ) * (l : ℝ)) +
                (f.C : ℝ) * ((u : ℝ) * (q₀ : ℝ) * (xy.2 : ℝ) + (u : ℝ) * (l : ℝ)) ^ 2))) =
        ∑ᶠ xy : ℤ × ℤ,
          ((Υ (2 * (u : ℝ) * (((q₀ : ℤ) * xy.1 + (k : ℤ) : ℤ) : ℝ) / X) *
            Υ ((u : ℝ) * (((q₀ : ℤ) * xy.2 + (l : ℤ) : ℤ) : ℝ) / X) : ℝ) : ℂ) *
            eChar (((r : ℝ) / q + β) *
              (f.eval (2 * ((u : ℤ) * ((q₀ : ℤ) * xy.1 + (k : ℤ))))
                ((u : ℤ) * ((q₀ : ℤ) * xy.2 + (l : ℤ))) : ℝ)) := by
      have hfin_kl : (Function.support fun xy : ℤ × ℤ =>
          ((Υ ((2 * (u : ℝ) * (q₀ : ℝ) * (xy.1 : ℝ) + 2 * (u : ℝ) * (k : ℝ)) / X) *
            Υ (((u : ℝ) * (q₀ : ℝ) * (xy.2 : ℝ) + (u : ℝ) * (l : ℝ)) / X) : ℝ) : ℂ) *
            eChar (β * ((f.A : ℝ) * (2 * (u : ℝ) * (q₀ : ℝ) * (xy.1 : ℝ) + 2 * (u : ℝ) * (k : ℝ)) ^ 2 +
              2 * (f.B : ℝ) * (2 * (u : ℝ) * (q₀ : ℝ) * (xy.1 : ℝ) + 2 * (u : ℝ) * (k : ℝ)) *
                ((u : ℝ) * (q₀ : ℝ) * (xy.2 : ℝ) + (u : ℝ) * (l : ℝ)) +
              (f.C : ℝ) * ((u : ℝ) * (q₀ : ℝ) * (xy.2 : ℝ) + (u : ℝ) * (l : ℝ)) ^ 2))).Finite := by
        have hinj : Function.Injective (fun xy : ℤ × ℤ => ((q₀ : ℤ) * xy.1 + (k : ℤ), (q₀ : ℤ) * xy.2 + (l : ℤ))) := by
          intro p₁ p₂ h
          have hq0ne : (q₀ : ℤ) ≠ 0 := by omega
          exact Prod.ext (mul_left_cancel₀ hq0ne (add_right_cancel (congrArg Prod.fst h)))
            (mul_left_cancel₀ hq0ne (add_right_cancel (congrArg Prod.snd h)))
        refine (hfin_reparam.preimage hinj.injOn).subset fun xy hxy => ?_
        rw [Set.mem_preimage, Function.mem_support]
        rw [Function.mem_support] at hxy
        intro h0
        apply hxy
        have harg1 : 2 * (u : ℝ) * (q₀ : ℝ) * (xy.1 : ℝ) + 2 * (u : ℝ) * (k : ℝ) =
            2 * (u : ℝ) * (((q₀ : ℤ) * xy.1 + (k : ℤ) : ℤ) : ℝ) := by push_cast; ring
        have harg2 : (u : ℝ) * (q₀ : ℝ) * (xy.2 : ℝ) + (u : ℝ) * (l : ℝ) =
            (u : ℝ) * (((q₀ : ℤ) * xy.2 + (l : ℤ) : ℤ) : ℝ) := by push_cast; ring
        have he_ne : eChar (((r : ℝ) / q + β) *
            (f.eval (2 * ((u : ℤ) * ((q₀ : ℤ) * xy.1 + (k : ℤ))))
              ((u : ℤ) * ((q₀ : ℤ) * xy.2 + (l : ℤ))) : ℝ)) ≠ 0 := Complex.exp_ne_zero _
        have hΥ0 : ((Υ (2 * (u : ℝ) * (((q₀ : ℤ) * xy.1 + (k : ℤ) : ℤ) : ℝ) / X) *
            Υ ((u : ℝ) * (((q₀ : ℤ) * xy.2 + (l : ℤ) : ℤ) : ℝ) / X) : ℝ) : ℂ) = 0 :=
          (mul_eq_zero.mp h0).resolve_right he_ne
        rw [harg1, harg2, hΥ0, zero_mul]
      rw [mul_finsum_complex _ _ hfin_kl]
      refine finsum_congr fun xy => ?_
      have harg1 : 2 * (u : ℝ) * (q₀ : ℝ) * (xy.1 : ℝ) + 2 * (u : ℝ) * (k : ℝ) =
          2 * (u : ℝ) * (((q₀ : ℤ) * xy.1 + (k : ℤ) : ℤ) : ℝ) := by push_cast; ring
      have harg2 : (u : ℝ) * (q₀ : ℝ) * (xy.2 : ℝ) + (u : ℝ) * (l : ℝ) =
          (u : ℝ) * (((q₀ : ℤ) * xy.2 + (l : ℤ) : ℤ) : ℝ) := by push_cast; ring
      rw [harg1, harg2, ← mul_assoc, mul_comm (eqChar q₀ _), mul_assoc]
      congr 1
      have hphase_split :
          eChar (((r : ℝ) / q + β) *
            (f.eval (2 * ((u : ℤ) * ((q₀ : ℤ) * xy.1 + (k : ℤ))))
              ((u : ℤ) * ((q₀ : ℤ) * xy.2 + (l : ℤ))) : ℝ)) =
          eChar (((r : ℝ) / q) *
            (f.eval (2 * ((u : ℤ) * ((q₀ : ℤ) * xy.1 + (k : ℤ))))
              ((u : ℤ) * ((q₀ : ℤ) * xy.2 + (l : ℤ))) : ℝ)) *
          eChar (β *
            (f.eval (2 * ((u : ℤ) * ((q₀ : ℤ) * xy.1 + (k : ℤ))))
              ((u : ℤ) * ((q₀ : ℤ) * xy.2 + (l : ℤ))) : ℝ)) := by
        rw [← eChar_add]; congr 1; ring
      rw [hphase_split]
      congr 1
      · have hcomm2u : 2 * ((u : ℤ) * ((q₀ : ℤ) * xy.1 + (k : ℤ))) =
            (u : ℤ) * (2 * ((q₀ : ℤ) * xy.1 + (k : ℤ))) := by ring
        rw [hcomm2u, binaryQuadForm_eval_scale, mul_sq_div_eq_u0_div_q0 hq]
        symm
        refine eqChar_eq_of_dvd hq₀ ?_
        have hf_dvd := binaryQuadForm_eval_mod f
          (q := (q₀ : ℤ)) (x₁ := 2 * ((q₀ : ℤ) * xy.1 + (k : ℤ))) (x₂ := 2 * (k : ℤ))
          (y₁ := (q₀ : ℤ) * xy.2 + (l : ℤ)) (y₂ := (l : ℤ))
          ⟨2 * xy.1, by ring⟩ ⟨xy.2, by ring⟩
        have hdiff : r * (u₀ : ℤ) * f.eval (2 * ((q₀ : ℤ) * xy.1 + (k : ℤ))) ((q₀ : ℤ) * xy.2 + (l : ℤ)) -
            r * (u₀ : ℤ) * f.eval (2 * (k : ℤ)) (l : ℤ) =
            (r * (u₀ : ℤ)) * (f.eval (2 * ((q₀ : ℤ) * xy.1 + (k : ℤ))) ((q₀ : ℤ) * xy.2 + (l : ℤ)) -
              f.eval (2 * (k : ℤ)) (l : ℤ)) := by ring
        rw [hdiff]
        exact dvd_mul_of_dvd_right hf_dvd _
      · congr 2
        unfold Sec5b.BinaryQuadForm.eval
        push_cast
        ring
    rwa [htarget] at hpoiss
  have hsum_all := hasSum_sum fun k hk => hasSum_sum fun l hl => hterm_hasSum k hk l hl
  refine hsum_all.congr_fun fun nm => ?_
  unfold Sf2
  have hterm_eq : ∀ k l : ℕ,
      eqChar q₀ (r * (u₀ : ℤ) * f.eval (2 * (k : ℤ)) (l : ℤ)) *
        ((1 / ((((2 * (u : ℝ) * (q₀ : ℝ) : ℝ) : ℂ) * (((u : ℝ) * (q₀ : ℝ) : ℝ) : ℂ)))) *
          eChar ((nm.1 : ℝ) * (2 * (u : ℝ) * (k : ℝ)) / (2 * (u : ℝ) * (q₀ : ℝ)) +
            (nm.2 : ℝ) * ((u : ℝ) * (l : ℝ)) / ((u : ℝ) * (q₀ : ℝ))) *
          Jf f Υ X β ((nm.1 : ℝ) / (2 * (u : ℝ) * (q₀ : ℝ)))
            ((nm.2 : ℝ) / ((u : ℝ) * (q₀ : ℝ)))) =
      (1 / (2 * (u : ℂ) ^ 2)) *
        Jf f Υ X β ((nm.1 : ℝ) / (2 * (u : ℝ) * (q₀ : ℝ)))
          ((nm.2 : ℝ) / ((u : ℝ) * (q₀ : ℝ))) *
        ((1 / ((q₀ : ℂ) ^ 2)) *
          eqChar q₀ (r * (u₀ : ℤ) * f.eval (2 * (k : ℤ)) (l : ℤ) + nm.1 * (k : ℤ) + nm.2 * (l : ℤ))) := by
    intro k l
    have hphase_kl :
        eChar ((nm.1 : ℝ) * (2 * (u : ℝ) * (k : ℝ)) / (2 * (u : ℝ) * (q₀ : ℝ)) +
          (nm.2 : ℝ) * ((u : ℝ) * (l : ℝ)) / ((u : ℝ) * (q₀ : ℝ))) =
        eqChar q₀ (nm.1 * (k : ℤ) + nm.2 * (l : ℤ)) := by
      unfold eqChar
      congr 1
      push_cast
      field_simp [hu_posR.ne', hq₀_posR.ne']
    rw [hphase_kl]
    have hcombine :
        eqChar q₀ (r * (u₀ : ℤ) * f.eval (2 * (k : ℤ)) (l : ℤ)) *
          eqChar q₀ (nm.1 * (k : ℤ) + nm.2 * (l : ℤ)) =
        eqChar q₀ (r * (u₀ : ℤ) * f.eval (2 * (k : ℤ)) (l : ℤ) + nm.1 * (k : ℤ) + nm.2 * (l : ℤ)) := by
      rw [← eqChar_add]; congr 1; ring
    have h1 : (1 / ((((2 * (u : ℝ) * (q₀ : ℝ) : ℝ) : ℂ) * (((u : ℝ) * (q₀ : ℝ) : ℝ) : ℂ)))) =
        (1 / (2 * (u : ℂ) ^ 2)) * (1 / ((q₀ : ℂ) ^ 2)) := by
      push_cast; ring
    rw [h1]
    calc eqChar q₀ (r * (u₀ : ℤ) * f.eval (2 * (k : ℤ)) (l : ℤ)) *
          ((1 / (2 * (u : ℂ) ^ 2)) * (1 / (q₀ : ℂ) ^ 2) *
            eqChar q₀ (nm.1 * (k : ℤ) + nm.2 * (l : ℤ)) *
            Jf f Υ X β ((nm.1 : ℝ) / (2 * (u : ℝ) * (q₀ : ℝ)))
              ((nm.2 : ℝ) / ((u : ℝ) * (q₀ : ℝ))))
        = (1 / (2 * (u : ℂ) ^ 2)) *
            Jf f Υ X β ((nm.1 : ℝ) / (2 * (u : ℝ) * (q₀ : ℝ)))
              ((nm.2 : ℝ) / ((u : ℝ) * (q₀ : ℝ))) *
            ((1 / (q₀ : ℂ) ^ 2) *
              (eqChar q₀ (r * (u₀ : ℤ) * f.eval (2 * (k : ℤ)) (l : ℤ)) *
                eqChar q₀ (nm.1 * (k : ℤ) + nm.2 * (l : ℤ)))) := by ring
      _ = _ := by rw [hcombine]
  simp_rw [hterm_eq, ← Finset.mul_sum]

section RfuNonzeroHelper

private theorem support_Rfu_finite (f : Sec5b.BinaryQuadForm) (Υ : Sec3.SmoothWeight)
    {X : ℝ} (hX : 0 < X) (u : ℕ) (θ : ℝ) :
    (Function.support fun xy : ℤ × ℤ =>
      if (u : ℤ) ∣ 2 * xy.1 ∧ (u : ℤ) ∣ xy.2 then
        ((Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) : ℝ) : ℂ) *
          eChar (θ * (f.eval (2 * xy.1) xy.2 : ℝ))
      else 0).Finite := by
  refine ((Set.finite_Icc (0 : ℤ) ⌈2 * X⌉).prod (Set.finite_Icc (0 : ℤ) ⌈2 * X⌉)).subset ?_
  intro xy hxy
  rw [Function.mem_support] at hxy
  have hne : Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) ≠ 0 := by
    intro h0
    apply hxy
    split_ifs <;> simp [h0]
  have h1 : 2 * (xy.1 : ℝ) / X ∈ Set.Icc (1 : ℝ) 2 :=
    Υ.tsupport_subset (subset_tsupport _ (left_ne_zero_of_mul hne))
  have h2 : (xy.2 : ℝ) / X ∈ Set.Icc (1 : ℝ) 2 :=
    Υ.tsupport_subset (subset_tsupport _ (right_ne_zero_of_mul hne))
  have hx1 : (0 : ℝ) ≤ (xy.1 : ℝ) := by
    have := (le_div_iff₀ hX).mp h1.1
    linarith
  have hx2 : (xy.1 : ℝ) ≤ 2 * X := by
    have := (div_le_iff₀ hX).mp h1.2
    linarith
  have hy1 : (0 : ℝ) ≤ (xy.2 : ℝ) := by
    have := (le_div_iff₀ hX).mp h2.1
    linarith
  have hy2 : (xy.2 : ℝ) ≤ 2 * X := by
    have := (div_le_iff₀ hX).mp h2.2
    linarith
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact_mod_cast hx1
  · exact Int.le_ceil_iff.mpr (by linarith [Int.le_ceil (2 * X)])
  · exact_mod_cast hy1
  · exact Int.le_ceil_iff.mpr (by linarith [Int.le_ceil (2 * X)])

end RfuNonzeroHelper

/-- Nonzero witness for `Rfu_hat` at both odd (`u = 1`) and even (`u = 2`) values of `u`:
for every binary quadratic form `f` and smooth weight `Υ`, there exists `X > 0` with
`Rfu_hat f Υ X 1 0 ≠ 0` and `Rfu_hat f Υ X 2 0 ≠ 0`. -/
theorem exists_Rfu_hat_ne_zero (f : Sec5b.BinaryQuadForm) (Υ : Sec3.SmoothWeight) :
    ∃ X : ℝ, 0 < X ∧ Rfu_hat f Υ X 1 0 ≠ 0 ∧ Rfu_hat f Υ X 2 0 ≠ 0 := by
  have hne : ∃ t₀ : ℝ, Υ t₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : ∫ x, Υ x = 0 := by simp [hall]
    linarith [Υ.integral_eq_one]
  rcases hne with ⟨t₀, ht₀⟩
  have ht₀_mem : t₀ ∈ Set.Icc (1 : ℝ) 2 := Υ.tsupport_subset (subset_tsupport _ ht₀)
  have ht₀_pos : 0 < t₀ := lt_of_lt_of_le zero_lt_one ht₀_mem.1
  have hΥ_pos : 0 < Υ t₀ := lt_of_le_of_ne (Υ.nonneg t₀) (Ne.symm ht₀)
  have hpos : ∀ u : ℕ, (u : ℤ) ∣ 2 → Rfu_hat f Υ (2 / t₀) u 0 ≠ 0 := by
    intro u hu
    have hfin := support_Rfu_finite f Υ (div_pos two_pos ht₀_pos) u 0
    set s := hfin.toFinset
    unfold Rfu_hat
    rw [finsum_eq_sum _ hfin]
    intro h0
    have he0 : ∀ z : ℝ, eChar (0 * z) = 1 := fun z => by simp [eChar]
    have hre : (∑ xy ∈ s,
        if (u : ℤ) ∣ 2 * xy.1 ∧ (u : ℤ) ∣ xy.2 then
          ((Υ (2 * (xy.1 : ℝ) / (2 / t₀)) * Υ ((xy.2 : ℝ) / (2 / t₀)) : ℝ) : ℂ)
        else 0).re = 0 := by
      have h0' : (∑ xy ∈ s,
          if (u : ℤ) ∣ 2 * xy.1 ∧ (u : ℤ) ∣ xy.2 then
            ((Υ (2 * (xy.1 : ℝ) / (2 / t₀)) * Υ ((xy.2 : ℝ) / (2 / t₀)) : ℝ) : ℂ) *
              eChar (0 * (f.eval (2 * xy.1) xy.2 : ℝ))
          else 0) = 0 := h0
      simp_rw [he0, mul_one] at h0'
      rw [h0']; rfl
    rw [Complex.re_sum] at hre
    have hterm_nn : ∀ xy ∈ s,
        0 ≤ (if (u : ℤ) ∣ 2 * xy.1 ∧ (u : ℤ) ∣ xy.2 then
          ((Υ (2 * (xy.1 : ℝ) / (2 / t₀)) * Υ ((xy.2 : ℝ) / (2 / t₀)) : ℝ) : ℂ)
        else 0).re := by
      intro xy _
      split_ifs
      · exact mul_nonneg (Υ.nonneg _) (Υ.nonneg _)
      · simp
    have harg : (2 : ℝ) * (1 : ℝ) / (2 / t₀) = t₀ ∧ (2 : ℝ) / (2 / t₀) = t₀ := by
      constructor <;> field_simp
    have hd : (u : ℤ) ∣ 2 * (1 : ℤ) ∧ (u : ℤ) ∣ (2 : ℤ) := ⟨by simpa using hu, hu⟩
    have hmem : ((1 : ℤ), (2 : ℤ)) ∈ s := by
      rw [Set.Finite.mem_toFinset, Function.mem_support]
      rw [ite_eq_left_iff.mpr (fun h => absurd hd h)]
      rw [he0, mul_one]
      simp only [Int.cast_one, Int.cast_ofNat, mul_one, harg.2]
      exact_mod_cast mul_ne_zero ht₀ ht₀
    have hle := Finset.single_le_sum hterm_nn hmem
    have hval : (if (u : ℤ) ∣ 2 * (1 : ℤ) ∧ (u : ℤ) ∣ (2 : ℤ) then
        ((Υ (2 * ((1 : ℤ) : ℝ) / (2 / t₀)) * Υ (((2 : ℤ) : ℝ) / (2 / t₀)) : ℝ) : ℂ)
      else 0).re = Υ t₀ * Υ t₀ := by
      rw [ite_eq_left_iff.mpr (fun h => absurd hd h)]
      simp only [Int.cast_one, Int.cast_ofNat, mul_one, harg.2, Complex.ofReal_re]
    rw [hval, hre] at hle
    linarith [mul_pos hΥ_pos hΥ_pos]
  exact ⟨2 / t₀, div_pos two_pos ht₀_pos, hpos 1 (one_dvd 2), hpos 2 (dvd_refl 2)⟩

end Apollonian.Sec8
