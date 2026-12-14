module

public import Apollonian.Sec3a
public import Apollonian.Sec5b1
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Apollonian.Sec7_Imports
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.PSeries
import PaperLib.Analysis.Fourier.MultivariatePoissonSummation
import PaperLib.NumberTheory.Divisor.WigertBound
import TauCeti.Analysis.Fourier.NonstationaryPhase

/-!
# Section 7: Minor Arcs I — Case $q < Q_0$ (`Apollonian.Sec7`)

Bourgain and Kontorovich (with Appendix by Varjú), *On the local-global conjecture for integral
Apollonian gaskets* (Invent. Math., 2013), §7, pp. 40–43, eqs. (7.1)–(7.8):

1. Real evaluation `evalReal` of binary quadratic forms, reduced fraction parameters
   `qtildeVal`, `u0Val`, `q0Val` of eq. (7.3), and the inner exponential sum `Rhat_fu`
   of eqs. (7.1)–(7.2) (both even and odd $u$, p. 40).
2. The two-dimensional oscillatory integral `Jf` of eq. (7.5) and **Lemma 7.1** (eq. 7.4, p. 41)
   stated for both even $u$ (`lemma_7_1_even`) and odd $u$ (including the main term $u = 1$,
   split by parity of $q_0$ into `lemma_7_1_odd_odd` and `lemma_7_1_odd_even` so `Sec5b1` bounds
   apply verbatim without breaking form validity).
3. Stationary phase (eq. 7.8) and non-stationary phase decay (eq. 7.7) bounds on `Jf`
   (`norm_Jf_le_sq`, `norm_Jf_le_stationary`, `norm_Jf_nonstationary`) and **Proposition 7.2**
   (eq. 7.6, p. 42) in both non-division (`prop_7_2_mul`) and division (`prop_7_2`) forms,
   allowing the pointwise implicit constants to depend on the fixed smooth weight `Υ`
   (`Deviation: E-701`).
4. Positive primitive null vectors `IsPosPrimNull` (covering `Sec3.swapCoord j v₀` for all
   `j : Fin 4`, errata `E-207`), family specialization `prop_7_2_family`, the pointwise
   minor-arc bounds `norm_RNU_hat_minor_I` (weight-dependent helper) and
   `norm_RNU_hat_minor_I_uniform` (§1.4 uniform-in-`Υ` constant, p. 42), and **Theorem 7.3**
   (pp. 42–43: `theorem_7_3_IQ0K0`, `theorem_7_3_IQ0`, `theorem_7_3`) matching `Sec3c.arcBounds`'s
   exact quantifier order (`η, C` independent of `Υ`, threshold `N₀` depending on `Υ`).
5. Joint non-vacuity witnesses (`joint_witness_prop_7_2`, `joint_witness_theorem_7_3`).

The §1.4 uniform-in-`Υ` printed forms of Proposition 7.2 (eq. 7.6) and stationary phase (eq. 7.8)
on the true Apollonian family and minor-arc domain are recorded and refuted outright for every
`P : Sec3.CircleParams` in the leaf file `Apollonian.Sec7_Printed` (`Printed.prop_7_2_false`,
`Printed.eq_7_8_false`, errata `E-701`).
This module imports `Sec3a`–`Sec3c` and `Sec5b1` (never `Sec3`) to keep the dependency DAG acyclic.

**Standing choices (see `STANDING_HYPOTHESES.md`).** All hypotheses are passed explicitly (zero
proposition-typed `variable` binders): the quadruple `v : Fin 4 → ℤ` (with `IsPosPrimNull v`),
exponent package `P : Sec3.CircleParams`, smooth weight `Υ : Sec3.SmoothWeight`, and growing
parameter `N`.
-/

public section

namespace Apollonian.Sec7

/-! ### 1. Real evaluation, reduced parameters (7.3), and $\widehat{\mathcal{R}}_{f, u}$ (7.1)–(7.2) -/

/-- Paper: §2.2, eq. (2.14), p. 9; §7, eq. (7.5), p. 41.
Evaluation of an integral binary quadratic form $f(x, y) = A x^2 + 2 B x y + C y^2$ at real
coordinates $(x, y) \in \mathbb{R}^2$. -/
@[expose] def evalReal (f : Sec5b.BinaryQuadForm) (x y : ℝ) : ℝ :=
  (f.A : ℝ) * x ^ 2 + 2 * (f.B : ℝ) * x * y + (f.C : ℝ) * y ^ 2

/-- Characterizing lemma: on integer arguments, `evalReal` coincides with `BinaryQuadForm.eval`. -/
theorem evalReal_int (f : Sec5b.BinaryQuadForm) (x y : ℤ) :
    evalReal f (x : ℝ) (y : ℝ) = (f.eval x y : ℝ) := by
  simp only [evalReal, Sec5b.BinaryQuadForm.eval, Int.cast_add, Int.cast_mul, Int.cast_pow,
    Int.cast_ofNat]

/-- Paper: §7, p. 40 ($f(xu, yu) = u^2 f(x, y)$).
Homogeneity of degree $2$ for `evalReal`. -/
theorem evalReal_scale (f : Sec5b.BinaryQuadForm) (c x y : ℝ) :
    evalReal f (c * x) (c * y) = c ^ 2 * evalReal f x y := by
  simp only [evalReal]
  ring

/-- Paper: §7, eq. (7.3), p. 40. $\tilde{q} := \gcd(u^2, q)$. -/
@[expose] def qtildeVal (q u : ℕ) : ℕ :=
  Nat.gcd (u ^ 2) q

/-- Paper: §7, eq. (7.3), p. 40. $u_0 := u^2 / \tilde{q}$, the reduced numerator of $u^2 / q$. -/
@[expose] def u0Val (q u : ℕ) : ℕ :=
  u ^ 2 / qtildeVal q u

/-- Paper: §7, eq. (7.3), p. 40. $q_0 := q / \tilde{q}$, the reduced denominator of $u^2 / q$. -/
@[expose] def q0Val (q u : ℕ) : ℕ :=
  q / qtildeVal q u

/-- Paper: §7, eq. (7.3), p. 40.
Basic arithmetic specification of $(\tilde{q}, u_0, q_0)$ for $1 \le q$ and $1 \le u$:
$u^2 / q = u_0 / q_0$ in lowest terms (`Nat.Coprime u₀ q₀`), $1 \le q_0 \mid q$, $1 \le u_0 \mid u^2$,
and $q \le q_0 u^2$ (giving $q_0^{-1/2} \le u q^{-1/2}$). -/
theorem reducedParams_spec {q u : ℕ} (hq : 1 ≤ q) (hu : 1 ≤ u) :
    1 ≤ qtildeVal q u ∧
    1 ≤ u0Val q u ∧
    1 ≤ q0Val q u ∧
    q0Val q u ∣ q ∧
    u0Val q u ∣ u ^ 2 ∧
    Nat.Coprime (u0Val q u) (q0Val q u) ∧
    q ≤ q0Val q u * u ^ 2 ∧
    (u0Val q u : ℝ) / (q0Val q u : ℝ) = (u : ℝ) ^ 2 / (q : ℝ) := by
  have hg : 0 < qtildeVal q u := Nat.gcd_pos_of_pos_right _ hq
  have hd : qtildeVal q u ∣ u ^ 2 := Nat.gcd_dvd_left _ _
  have he : qtildeVal q u ∣ q := Nat.gcd_dvd_right _ _
  have hs : 0 < u ^ 2 := pow_pos hu _
  have hl := Nat.le_of_dvd hs hd
  have hp : 0 < q0Val q u := Nat.div_pos (Nat.le_of_dvd hq he) hg
  refine ⟨hg, Nat.div_pos hl hg, hp, Nat.div_dvd_of_dvd he, Nat.div_dvd_of_dvd hd,
    Nat.coprime_div_gcd_div_gcd hg, ?_, ?_⟩
  · exact (Nat.div_mul_cancel he).symm.le.trans (Nat.mul_le_mul_left _ hl)
  · rw [div_eq_div_iff (by positivity) (by positivity)]
    exact_mod_cast (calc
      u0Val q u * q = u0Val q u * (q0Val q u * qtildeVal q u) :=
        congrArg (_ * ·) (Nat.div_mul_cancel he).symm
      _ = u0Val q u * qtildeVal q u * q0Val q u := by ring
      _ = u ^ 2 * q0Val q u := congrArg (· * _) (Nat.div_mul_cancel hd))

/-- Paper: §7, p. 40 (below eq. 7.1).
The inner quadratic exponential sum restricted to $2x \equiv 0 \pmod{u}$ and $y \equiv 0 \pmod{u}$:
$$\widehat{\mathcal{R}}_{f, u}(\theta) :=
\sum_{\substack{2x \equiv 0 (u) \\ y \equiv 0 (u)}}
\Upsilon\Big(\frac{2x}{X}\Big)\Upsilon\Big(\frac{y}{X}\Big) e\big(\theta\, f(2x, y)\big).$$
For $X > 0$, the summand has finite support in $\mathbb{Z}^2$ because $\operatorname{supp}\Upsilon \subseteq [1, 2]$. -/
@[expose] noncomputable def Rhat_fu (f : Sec5b.BinaryQuadForm) (Υ : Sec3.SmoothWeight)
    (X : ℝ) (u : ℕ) (θ : ℝ) : ℂ :=
  ∑ᶠ xy : ℤ × ℤ,
    if (u : ℤ) ∣ 2 * xy.1 ∧ (u : ℤ) ∣ xy.2 then
      ((Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) : ℝ) : ℂ) *
        eChar (θ * (f.eval (2 * xy.1) xy.2 : ℝ))
    else 0

section

private theorem char_add (x y : ℝ) : eChar (x + y) = eChar x * eChar y := by
  rw [eChar, Complex.ofReal_add, mul_add, Complex.exp_add, eChar, eChar]

private theorem char_norm (x : ℝ) : ‖eChar x‖ = 1 := by
  rw [eChar, Complex.norm_exp]
  simp

private theorem weight_mem (Υ : Sec3.SmoothWeight) {x X : ℝ} (hX : 0 < X)
    (hx : Υ (x / X) ≠ 0) : X ≤ x ∧ x ≤ 2 * X := by
  have h := Υ.tsupport_subset (subset_tsupport _ (Function.mem_support.mpr hx))
  exact ⟨(one_le_div hX).mp h.1, (div_le_iff₀ hX).mp h.2⟩

private theorem box_mem (Υ : Sec3.SmoothWeight) {X : ℝ} (hX : 0 < X) (z : ℤ × ℤ)
    (h : Υ (2 * (z.1 : ℝ) / X) * Υ ((z.2 : ℝ) / X) ≠ 0) :
    z ∈ Finset.Icc 1 ⌈2 * X⌉ ×ˢ Finset.Icc 1 ⌈2 * X⌉ := by
  obtain ⟨a, b⟩ := weight_mem Υ hX (left_ne_zero_of_mul h)
  obtain ⟨c, d⟩ := weight_mem Υ hX (right_ne_zero_of_mul h)
  have e := Int.le_ceil (2 * X)
  rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  have hx : (0 : ℝ) < z.1 := by linarith
  exact ⟨⟨Int.add_one_le_of_lt (by exact_mod_cast hx),
    by exact_mod_cast (by linarith : (z.1 : ℝ) ≤ ↑⌈2 * X⌉)⟩,
    Int.add_one_le_of_lt (by exact_mod_cast hX.trans_le c), by exact_mod_cast d.trans e⟩

private theorem mobius_filter (x y : ℤ) (hy : 1 ≤ y) (U : ℝ) :
    (Finset.Ico 1 ⌈U⌉₊).filter (fun u : ℕ => (u : ℤ) ∣ x ∧ (u : ℤ) ∣ y) =
      (Int.gcd x y).divisors.filter (fun u : ℕ => (u : ℝ) < U) := by
  have h : Int.gcd x y ≠ 0 := fun hz => (by omega : y ≠ 0) (Int.gcd_eq_zero_iff.mp hz).2
  ext u
  simp only [Finset.mem_filter, Finset.mem_Ico, Nat.lt_ceil, Nat.mem_divisors, h, ne_eq,
    not_false_eq_true, and_true]
  have hd : u ∣ Int.gcd x y ↔ (u : ℤ) ∣ x ∧ (u : ℤ) ∣ y := by
    rw [Int.gcd, Nat.dvd_gcd_iff, Int.natCast_dvd, Int.natCast_dvd]
  rw [← hd]
  exact ⟨fun a => ⟨a.2, a.1.2⟩, fun a => ⟨⟨Nat.pos_of_dvd_of_pos a.1 (Nat.pos_of_ne_zero h),
    a.2⟩, a.1⟩⟩

end

/-- Paper: §7, eq. (7.1), p. 40.
Reversal of summation order in $\widehat{\mathcal{R}_N^U}(\theta)$ of eq. (3.9):
$$\widehat{\mathcal{R}_N^U}(\theta) = \sum_{1 \le u < U} \mu(u) \sum_{\mathfrak{f} \in \mathfrak{F}_T}
e(-a\theta)\,\widehat{\mathcal{R}}_{f, u}(\theta),$$
where $\mathfrak{f} = f - a$ (`Sec5b.tag v p`). -/
theorem eq_7_1 (v : Fin 4 → ℤ) (Υ : Sec3.SmoothWeight) (P : Sec3.CircleParams)
    {N : ℝ} (hN : 0 < N) (θ : ℝ) :
    Sec3.RNU_hat v Υ P N θ =
      ∑ u ∈ Finset.Ico 1 ⌈P.U N⌉₊, (ArithmeticFunction.moebius u : ℂ) *
        ∑ p ∈ Sec3.familyPairs v P N,
          eChar (-((Sec5b.tag v p).shift : ℝ) * θ) *
            Rhat_fu (Sec5b.tag v p).form Υ (Sec3.paramX N) u θ := by
  have hX : 0 < Sec3.paramX N := Real.rpow_pos_of_pos hN _
  let S := Finset.Icc 1 ⌈2 * Sec3.paramX N⌉ ×ˢ Finset.Icc 1 ⌈2 * Sec3.paramX N⌉
  rw [Sec3.RNU_hat]
  conv_rhs => simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.Ico 1 ⌈P.U N⌉₊)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [finsum_eq_sum_of_support_subset _ (s := S) (fun z hz => box_mem Υ hX z (by
    intro h
    apply Function.mem_support.mp hz
    simp only [h, zero_mul, Complex.ofReal_zero]))]
  have hf (u : ℕ) : Rhat_fu (Sec5b.tag v p).form Υ (Sec3.paramX N) u θ =
      ∑ z ∈ S, if (u : ℤ) ∣ 2 * z.1 ∧ (u : ℤ) ∣ z.2 then
        ((Υ (2 * (z.1 : ℝ) / Sec3.paramX N) * Υ ((z.2 : ℝ) / Sec3.paramX N) : ℝ) : ℂ) *
        eChar (θ * ((Sec5b.tag v p).form.eval (2 * z.1) z.2 : ℝ)) else 0 := by
    refine finsum_eq_sum_of_support_subset _ fun z hz => box_mem Υ hX z ?_
    intro h
    apply Function.mem_support.mp hz
    simp only [h, Complex.ofReal_zero, zero_mul, ite_self]
  simp_rw [hf, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.Ico 1 ⌈P.U N⌉₊)]
  refine Finset.sum_congr rfl fun z hz => ?_
  have hy := (Finset.mem_Icc.mp (Finset.mem_product.mp hz).2).1
  rw [← mobius_filter _ _ hy, Finset.sum_filter, Sec5b.ShiftedQuadForm.eval, Int.cast_sub,
    mul_sub, sub_eq_neg_add, mul_comm θ ((Sec5b.tag v p).shift : ℝ), ← neg_mul, char_add]
  simp only [Complex.ofReal_mul, Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  split <;> simp
  ring

section

private theorem lattice_reindex (f : Sec5b.BinaryQuadForm) (Υ : Sec3.SmoothWeight)
    (X θ : ℝ) {u : ℕ} (hu : 1 ≤ u) (d : ℤ) (hd : d ≠ 0)
    (h : ∀ x : ℤ, (u : ℤ) ∣ 2 * x ↔ d ∣ x) :
    Rhat_fu f Υ X u θ =
      ∑ᶠ z : ℤ × ℤ,
        ((Υ (2 * ((z.1 * d : ℤ) : ℝ) / X) * Υ (((z.2 * u : ℤ) : ℝ) / X) : ℝ) : ℂ) *
          eChar (θ * (f.eval (2 * (z.1 * d)) (z.2 * u) : ℝ)) := by
  classical
  let g := fun z : ℤ × ℤ => (z.1 * d, z.2 * u)
  have hinj : Function.Injective g := fun _ _ he =>
    Prod.ext (mul_right_cancel₀ hd (congrArg Prod.fst he))
      (mul_right_cancel₀ (by positivity : (u : ℤ) ≠ 0) (congrArg Prod.snd he))
  let G := fun z : ℤ × ℤ =>
    ((Υ (2 * (z.1 : ℝ) / X) * Υ ((z.2 : ℝ) / X) : ℝ) : ℂ) *
      eChar (θ * (f.eval (2 * z.1) z.2 : ℝ))
  refine Eq.trans ?_ (finsum_mem_range (f := G) hinj)
  refine finsum_congr fun z => ?_
  have hr : z ∈ Set.range g ↔ (u : ℤ) ∣ 2 * z.1 ∧ (u : ℤ) ∣ z.2 := by
    rw [h]
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨dvd_mul_left _ _, dvd_mul_left _ _⟩
    · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      exact ⟨(a, b), Prod.ext ((mul_comm _ _).trans ha.symm) ((mul_comm _ _).trans hb.symm)⟩
  rw [finsum_eq_if, hr]
  split_ifs <;> rfl

end

/-- Paper: §7, eq. (7.2), p. 40 (even $u$ case).
When $u \ge 1$ is even, substituting $2x = x' u$ and $y = y' u$ gives
$$\widehat{\mathcal{R}}_{f, u}(\theta) =
\sum_{x, y \in \mathbb{Z}} \Upsilon\Big(\frac{xu}{X}\Big)\Upsilon\Big(\frac{yu}{X}\Big)
e\big(\theta\, f(xu, yu)\big).$$ -/
theorem eq_7_2_even (f : Sec5b.BinaryQuadForm) (Υ : Sec3.SmoothWeight)
    {X : ℝ} (hX : 0 < X) {u : ℕ} (hu : 1 ≤ u) (heven : Even u) (θ : ℝ) :
    Rhat_fu f Υ X u θ =
      ∑ᶠ xy : ℤ × ℤ,
        ((Υ ((xy.1 : ℝ) * (u : ℝ) / X) * Υ ((xy.2 : ℝ) * (u : ℝ) / X) : ℝ) : ℂ) *
          eChar (θ * (f.eval (xy.1 * (u : ℤ)) (xy.2 * (u : ℤ)) : ℝ)) := by
  obtain ⟨k, hk⟩ := heven
  have hd : (k : ℤ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have he : (u : ℤ) = 2 * k := by exact_mod_cast (by omega : u = 2 * k)
  rw [lattice_reindex f Υ X θ hu k hd (fun x => by
    rw [he, mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)])]
  refine finsum_congr fun z => ?_
  have ht : 2 * (z.1 * (k : ℤ)) = z.1 * u := by rw [he]; ring
  have ht' : 2 * ((z.1 * (k : ℤ) : ℤ) : ℝ) / X = (z.1 : ℝ) * u / X := by
    rw [div_left_inj₀ hX.ne']
    exact_mod_cast ht
  rw [ht, ht', Int.cast_mul, Int.cast_natCast]

/-- Paper: §7, p. 40 (unnumbered display below eq. 7.2, odd $u$ case).
When $u$ is odd (including the main term $u = 1$), substituting $x = x' u$ and $y = y' u$ gives
$$\widehat{\mathcal{R}}_{f, u}(\theta) =
\sum_{x, y \in \mathbb{Z}} \Upsilon\Big(\frac{2xu}{X}\Big)\Upsilon\Big(\frac{yu}{X}\Big)
e\big(\theta\, f(2xu, yu)\big).$$ -/
theorem eq_7_2_odd (f : Sec5b.BinaryQuadForm) (Υ : Sec3.SmoothWeight)
    {X : ℝ} (hX : 0 < X) {u : ℕ} (hodd : Odd u) (θ : ℝ) :
    Rhat_fu f Υ X u θ =
      ∑ᶠ xy : ℤ × ℤ,
        ((Υ (2 * (xy.1 : ℝ) * (u : ℝ) / X) * Υ ((xy.2 : ℝ) * (u : ℝ) / X) : ℝ) : ℂ) *
          eChar (θ * (f.eval (2 * xy.1 * (u : ℤ)) (xy.2 * (u : ℤ)) : ℝ)) := by
  have hu : 1 ≤ u := hodd.pos
  have hc : IsCoprime (u : ℤ) 2 :=
    Int.isCoprime_iff_gcd_eq_one.mpr (by
      simpa [Int.gcd_def] using (Nat.coprime_two_right.mpr hodd).gcd_eq_one)
  rw [lattice_reindex f Υ X θ hu u (by positivity)
    (fun _ => ⟨fun h => hc.dvd_of_dvd_mul_left h, fun h => dvd_mul_of_dvd_right h _⟩)]
  refine finsum_congr fun z => ?_
  have ht : 2 * ((z.1 * u : ℤ) : ℝ) / X = 2 * (z.1 : ℝ) * u / X := by
    rw [div_left_inj₀ hX.ne', Int.cast_mul, Int.cast_natCast, mul_assoc]
  rw [ht, Int.cast_mul, Int.cast_natCast, mul_assoc (2 : ℤ)]

/-! ### 2. Oscillatory integral $\mathcal{J}_f$ (7.5) and Lemma 7.1 (7.4) -/

/-- Paper: §7, Lemma 7.1, eq. (7.5), p. 41.
The two-dimensional oscillatory integral
$$\mathcal{J}_f(X, \beta; \xi, \eta) :=
\iint_{(x, y) \in \mathbb{R}^2} \Upsilon\Big(\frac{x}{X}\Big)\Upsilon\Big(\frac{y}{X}\Big)
e\big(\beta f(x, y) - \xi x - \eta y\big)\,dx\,dy,$$
defined as a Bochner integral against product Lebesgue measure on $\mathbb{R} \times \mathbb{R}$. -/
@[expose] noncomputable def Jf (f : Sec5b.BinaryQuadForm) (Υ : Sec3.SmoothWeight)
    (X β ξ η : ℝ) : ℂ :=
  ∫ p : ℝ × ℝ,
    ((Υ (p.1 / X) * Υ (p.2 / X) : ℝ) : ℂ) *
      eChar (β * evalReal f p.1 p.2 - ξ * p.1 - η * p.2)

section

open MeasureTheory

private theorem weight_mass (Υ : Sec3.SmoothWeight) {X : ℝ} (hX : 0 < X) :
    ∫ p : ℝ × ℝ, Υ (p.1 / X) * Υ (p.2 / X) = X ^ 2 := by
  have h : ∫ x : ℝ, Υ (x / X) = X := by
    rw [Measure.integral_comp_div (fun x => Υ x) X, abs_of_pos hX, smul_eq_mul,
      Υ.integral_eq_one, mul_one]
  rw [Measure.volume_eq_prod, integral_prod_mul (fun x => Υ (x / X)) (fun y => Υ (y / X)),
    h, sq]

private theorem phase_regular (f : Sec5b.BinaryQuadForm) (Υ : Sec3.SmoothWeight)
    {X : ℝ} (hX : 0 < X) (β ξ η : ℝ) :
    let g := fun p : ℝ × ℝ => ((Υ (p.1 / X) * Υ (p.2 / X) : ℝ) : ℂ) *
      eChar (β * evalReal f p.1 p.2 - ξ * p.1 - η * p.2)
    ContDiff ℝ 3 g ∧ HasCompactSupport g := by
  intro g
  constructor
  · have hc : ContDiff ℝ 3 Υ.toFun := Υ.contDiff.of_le (by norm_num)
    have co : ContDiff ℝ 3 Complex.ofReal := Complex.ofRealCLM.contDiff
    dsimp only [g, evalReal, eChar]
    fun_prop
  · refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc.prod isCompact_Icc :
        IsCompact (Set.Icc X (2 * X) ×ˢ Set.Icc X (2 * X))) fun p hp => ?_
    have hw : Υ (p.1 / X) * Υ (p.2 / X) ≠ 0 := by
      intro h
      apply Function.mem_support.mp hp
      simp only [g, h, Complex.ofReal_zero, zero_mul]
    exact ⟨weight_mem Υ hX (left_ne_zero_of_mul hw), weight_mem Υ hX (right_ne_zero_of_mul hw)⟩

private theorem phase_integrable (f : Sec5b.BinaryQuadForm) (Υ : Sec3.SmoothWeight)
    {X : ℝ} (hX : 0 < X) (β ξ η : ℝ) :
    Integrable (fun p : ℝ × ℝ =>
      ((Υ (p.1 / X) * Υ (p.2 / X) : ℝ) : ℂ) *
        eChar (β * evalReal f p.1 p.2 - ξ * p.1 - η * p.2)) := by
  obtain ⟨hc, hs⟩ := phase_regular f Υ hX β ξ η
  exact hc.continuous.integrable_of_hasCompactSupport hs

end

/-- Characterizing Fubini lemma: for $X > 0$, `Jf` equals the iterated integral over $x$ and $y$. -/
theorem Jf_eq_iterated (f : Sec5b.BinaryQuadForm) (Υ : Sec3.SmoothWeight)
    {X : ℝ} (hX : 0 < X) (β ξ η : ℝ) :
    Jf f Υ X β ξ η =
      ∫ x : ℝ, ∫ y : ℝ,
        ((Υ (x / X) * Υ (y / X) : ℝ) : ℂ) *
          eChar (β * evalReal f x y - ξ * x - η * y) := by
  rw [Jf, MeasureTheory.Measure.volume_eq_prod]
  exact MeasureTheory.integral_prod _ (phase_integrable f Υ hX β ξ η)

/-- Sanity check (nonzero witness against integral totalization): for every $X > 0$,
$\mathcal{J}_f(X, 0; 0, 0) = X^2$. -/
theorem Jf_zero (f : Sec5b.BinaryQuadForm) (Υ : Sec3.SmoothWeight) {X : ℝ} (hX : 0 < X) :
    Jf f Υ X 0 0 0 = ((X ^ 2 : ℝ) : ℂ) := by
  simp only [Jf, zero_mul, sub_zero, eChar, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    mul_one, integral_complex_ofReal, weight_mass Υ hX]

section Poisson
open MeasureTheory FourierTransform

private theorem fourier_pair (g : ℝ × ℝ → ℂ) (n : Fin 2 → ℤ) :
    𝓕 (fun x : EuclideanSpace ℝ (Fin 2) => g (x 0, x 1)) (EuclideanSpace.intPoint n) =
      ∫ z : ℝ × ℝ, g z * eChar (-((n 0 : ℝ) * z.1 + (n 1 : ℝ) * z.2)) := by
  rw [Real.fourier_eq, ← (volume_preserving_finTwoArrow ℝ).integral_comp',
    ← (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).integral_comp']
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [Circle.smul_def, smul_eq_mul, mul_comm, Real.fourierChar_apply,
    PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply, Real.inner_apply,
    EuclideanSpace.intPoint_apply, EuclideanSpace.intPoint_apply, eChar]
  rw [show MeasurableEquiv.finTwoArrow ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm x) =
    (x 0, x 1) from rfl]
  dsimp only
  congr 2
  push_cast
  ring

-- Transfer both the summation identity and absolute convergence to integer pairs.
-- The coordinate map preserves volume, so the Fourier integral has no extra factor.
private theorem poisson_pair (g : ℝ × ℝ → ℂ) (hg : ContDiff ℝ 3 g)
    (hs : HasCompactSupport g) :
    HasSum (fun n : ℤ × ℤ => ∫ z : ℝ × ℝ,
      g z * eChar (-((n.1 : ℝ) * z.1 + (n.2 : ℝ) * z.2)))
      (∑' z : ℤ × ℤ, g (z.1, z.2)) := by
  let G := fun x : EuclideanSpace ℝ (Fin 2) => g (x 0, x 1)
  have hG : ContDiff ℝ (↑(3 : ℕ)) G := hg.comp
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff.prodMk
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff)
  have hS : HasCompactSupport G := hs.comp_homeomorph
    ((PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).trans Homeomorph.finTwoArrow)
  have h := (EuclideanSpace.summable_norm_fourier_of_contDiff_hasCompactSupport
    (by decide : 2 < 3) hG hS).of_norm.hasSum
  rw [← EuclideanSpace.tsum_eq_tsum_fourier_of_contDiff_hasCompactSupport
    (by decide : 2 < 3) hG hS] at h
  apply (finTwoArrowEquiv ℤ).hasSum_iff.mp
  rw [← (finTwoArrowEquiv ℤ).tsum_eq]
  simp only [G, EuclideanSpace.intPoint_apply] at h
  exact h.congr_fun fun n => (fourier_pair g n).symm

private theorem affine_integral (g : ℝ → ℂ) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (∫ x : ℝ, g (a * x + b)) = (a : ℂ)⁻¹ * ∫ x : ℝ, g x := by
  rw [Measure.integral_comp_mul_left (fun x => g (x + b)), integral_add_right_eq_self,
    abs_of_pos (inv_pos.mpr ha), Complex.real_smul, Complex.ofReal_inv]

private theorem affine_support (g : ℝ × ℝ → ℂ) (hs : HasCompactSupport g)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c d : ℝ) :
    HasCompactSupport (fun z : ℝ × ℝ => g (a * z.1 + c, b * z.2 + d)) :=
  hs.comp_homeomorph (((Homeomorph.mulLeft₀ a ha.ne').trans (Homeomorph.addRight c)).prodCongr
    ((Homeomorph.mulLeft₀ b hb.ne').trans (Homeomorph.addRight d)))

private theorem rect_integral (g : ℝ × ℝ → ℂ) (hg : Continuous g) (hs : HasCompactSupport g)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c d : ℝ) :
    (∫ z : ℝ × ℝ, g (a * z.1 + c, b * z.2 + d)) =
      (a : ℂ)⁻¹ * ((b : ℂ)⁻¹ * ∫ z, g z) := by
  have hc : Continuous (fun z : ℝ × ℝ => g (a * z.1 + c, b * z.2 + d)) := by fun_prop
  have hi := hc.integrable_of_hasCompactSupport (μ := volume) (affine_support g hs ha hb c d)
  rw [Measure.volume_eq_prod, integral_prod _ hi, integral_prod g (hg.integrable_of_hasCompactSupport hs)]
  have hh (x : ℝ) := affine_integral (fun y => g (x, y)) hb d
  simp_rw [hh]
  rw [affine_integral (fun x => (b : ℂ)⁻¹ * ∫ y, g (x, y)) ha c, integral_const_mul]

private theorem poisson_rect (g : ℝ × ℝ → ℂ) (hg : ContDiff ℝ 3 g) (hs : HasCompactSupport g)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c d : ℝ) :
    HasSum (fun n : ℤ × ℤ =>
      ((a : ℂ)⁻¹ * (b : ℂ)⁻¹) *
      (∫ z : ℝ × ℝ, g z * eChar (-((n.1 : ℝ) / a * z.1 + (n.2 : ℝ) / b * z.2))) *
      eChar ((n.1 : ℝ) / a * c + (n.2 : ℝ) / b * d))
      (∑' z : ℤ × ℤ, g (a * z.1 + c, b * z.2 + d)) := by
  refine (poisson_pair _ (by fun_prop) (affine_support g hs ha hb c d)).congr_fun fun n => ?_
  let G := fun z : ℝ × ℝ => g z * eChar (-((n.1 : ℝ) / a * z.1 + (n.2 : ℝ) / b * z.2))
  have hc : Continuous G := by
    have := hg.continuous
    simp only [G, eChar]
    fun_prop
  have h := rect_integral G hc (hs.mul_right) ha hb c d
  rw [mul_assoc (a : ℂ)⁻¹, ← h, ← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  dsimp only [G]
  rw [mul_assoc, ← char_add]
  congr 2
  field_simp
  ring

private theorem residue_tsum {m : ℕ} (hm : 1 ≤ m) (F : ℤ × ℤ → ℂ)
    (hF : Function.HasFiniteSupport F) :
    (∑ᶠ z, F z) = ∑ k ∈ Finset.range m, ∑ l ∈ Finset.range m,
      ∑' z : ℤ × ℤ, F (z.1 * m + k, z.2 * m + l) := by
  have : NeZero m := ⟨by omega⟩
  let e := (Equiv.prodProdProdComm (Fin m) (Fin m) ℤ ℤ).trans
    (Equiv.prodCongr ((Equiv.prodComm _ _).trans (Int.divModEquiv m).symm)
      ((Equiv.prodComm _ _).trans (Int.divModEquiv m).symm))
  have h : Summable (fun z => F (e z)) := e.summable_iff.mpr (summable_of_hasFiniteSupport hF)
  rw [← tsum_eq_finsum (L := SummationFilter.unconditional _) hF, ← e.tsum_eq,
    h.tsum_prod, tsum_fintype, Fintype.sum_prod_type]
  simp_rw [Finset.sum_range]
  rfl

private theorem lattice_support (g : ℝ × ℝ → ℂ) (hs : HasCompactSupport g)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (w : ℤ → ℤ → ℂ) :
    Function.HasFiniteSupport (fun z : ℤ × ℤ => w z.1 z.2 * g (a * z.1, b * z.2)) := by
  have h := (affine_support g hs ha hb 0 0).comp_isClosedEmbedding
    (Int.isClosedEmbedding_coe_real.prodMap Int.isClosedEmbedding_coe_real)
  simp only [add_zero] at h
  exact (isCompact_iff_finite.mp h.isCompact).subset (fun _ hz =>
    subset_tsupport _ (Function.mem_support.mpr (right_ne_zero_of_mul (Function.mem_support.mp hz))))

-- Split the lattice by residues before applying Poisson summation. The translation
-- in each cell gives the positive linear phase in the finite sum.
private theorem poisson_twist (g : ℝ × ℝ → ℂ) (hg : ContDiff ℝ 3 g) (hs : HasCompactSupport g)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {m : ℕ} (hm : 1 ≤ m) (w : ℤ → ℤ → ℂ)
    (hw : ∀ x y k l : ℤ, w (x * m + k) (y * m + l) = w k l) :
    HasSum (fun n : ℤ × ℤ =>
      (1 / ((a : ℂ) * b)) *
      (∫ z : ℝ × ℝ, g z * eChar (-((n.1 : ℝ) / (a * m) * z.1 + (n.2 : ℝ) / (b * m) * z.2))) *
      ((1 / (m : ℂ) ^ 2) * ∑ k ∈ Finset.range m, ∑ l ∈ Finset.range m,
        w k l * eqChar m (n.1 * k + n.2 * l)))
      (∑ᶠ z : ℤ × ℤ, w z.1 z.2 * g (a * z.1, b * z.2)) := by
  rw [residue_tsum hm _ (lattice_support g hs ha hb w)]
  have hm' : 0 < (m : ℝ) := by positivity
  have hp := fun k l : ℕ => (poisson_rect g hg hs (mul_pos ha hm') (mul_pos hb hm')
    (a * k) (b * l)).mul_left (w k l)
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, hw]
  have hx (a : ℝ) (x : ℤ) (k : ℕ) :
      a * ((x : ℝ) * m + k) = a * m * x + a * k := by ring
  simp_rw [hx, tsum_mul_left]
  refine (hasSum_sum (s := Finset.range m) fun k _ =>
    hasSum_sum (s := Finset.range m) fun l _ => hp k l).congr_fun fun n => ?_
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  have he : eqChar m (n.1 * k + n.2 * l) =
      eChar ((n.1 : ℝ) / (a * m) * (a * k) + (n.2 : ℝ) / (b * m) * (b * l)) := by
    rw [eqChar]
    congr 1
    push_cast
    field_simp
  rw [he]
  simp only [Complex.ofReal_mul, Complex.ofReal_natCast, mul_inv, one_div]
  ring

private theorem eqChar_congr {m : ℕ} (hm : 1 ≤ m) {x y : ℤ} (h : x ≡ y [ZMOD (m : ℤ)]) :
    eqChar m x = eqChar m y := by
  obtain ⟨t, ht⟩ := h.dvd
  have he : (y : ℝ) / m = (x : ℝ) / m + t := by
    have he' : y = x + m * t := by omega
    rw [he']
    push_cast
    field_simp
  have ht' : eChar t = 1 := by
    rw [eChar, Complex.ofReal_intCast, mul_comm, Complex.exp_int_mul_two_pi_mul_I]
  rw [eqChar, eqChar, he, char_add, ht', mul_one]

private theorem eqChar_add (m : ℕ) (x y : ℤ) :
    eqChar m (x + y) = eqChar m x * eqChar m y := by
  rw [eqChar, Int.cast_add, add_div, char_add, eqChar, eqChar]

private theorem eval_congr (f : Sec5b.BinaryQuadForm) {m x y k l : ℤ}
    (hx : x ≡ k [ZMOD m]) (hy : y ≡ l [ZMOD m]) :
    f.eval x y ≡ f.eval k l [ZMOD m] :=
  ((Int.ModEq.refl f.A |>.mul (hx.pow 2)).add
    (((Int.ModEq.refl (2 * f.B)).mul hx).mul hy)).add ((Int.ModEq.refl f.C).mul (hy.pow 2))

private theorem phase_factor (f : Sec5b.BinaryQuadForm) {q u : ℕ}
    (hu : 1 ≤ u) (hq : 1 ≤ q) (r x y : ℤ) (β : ℝ) :
    eqChar (q0Val q u) (r * (u0Val q u : ℤ) * f.eval x y) *
      eChar (β * evalReal f ((x : ℝ) * u) ((y : ℝ) * u)) =
    eChar (((r : ℝ) / q + β) * (f.eval (x * u) (y * u) : ℝ)) := by
  obtain ⟨_, _, _, _, _, _, _, he⟩ := reducedParams_spec hq hu
  rw [eqChar, ← char_add, ← evalReal_int f (x * u) (y * u)]
  push_cast
  rw [mul_comm (x : ℝ), mul_comm (y : ℝ), evalReal_scale, evalReal_int]
  congr 1
  linear_combination (r : ℝ) * (f.eval x y : ℝ) * he

-- The horizontal spacing is d times the vertical spacing. The periodic factor D
-- can also restrict the first coordinate to even residues when the modulus is even.
private theorem poisson_form (f : Sec5b.BinaryQuadForm) (Υ : Sec3.SmoothWeight)
    {X : ℝ} (hX : 0 < X) {q u : ℕ} (hu : 1 ≤ u) (hq : 1 ≤ q)
    (r : ℤ) (β : ℝ) (d : ℤ) (hd : 0 < d) (D : ℤ → ℂ)
    (hD : ∀ x k : ℤ, D (x * q0Val q u + k) = D k) :
    let m := q0Val q u
    HasSum (fun n : ℤ × ℤ =>
      (1 / ((d : ℂ) * (u : ℂ) ^ 2)) *
      Jf f Υ X β ((n.1 : ℝ) / (d * u * (m : ℝ))) ((n.2 : ℝ) / (u * (m : ℝ))) *
      ((1 / (m : ℂ) ^ 2) * ∑ k ∈ Finset.range m, ∑ l ∈ Finset.range m,
        D k * eqChar m (r * (u0Val q u : ℤ) * f.eval (d * k) l + n.1 * k + n.2 * l)))
      (∑ᶠ z : ℤ × ℤ, D z.1 *
        (((Υ ((d : ℝ) * z.1 * u / X) * Υ ((z.2 : ℝ) * u / X) : ℝ) : ℂ) *
        eChar (((r : ℝ) / q + β) * (f.eval (d * z.1 * u) (z.2 * u) : ℝ)))) := by
  intro m
  have hm : 1 ≤ m := (reducedParams_spec hq hu).2.2.1
  let w := fun x y : ℤ => D x * eqChar m (r * (u0Val q u : ℤ) * f.eval (d * x) y)
  have hw (x y k l : ℤ) : w (x * m + k) (y * m + l) = w k l := by
    have he (x k : ℤ) : x * m + k ≡ k [ZMOD (m : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      exact ⟨-x, by ring⟩
    dsimp only [w]
    rw [hD]
    exact congrArg (_ * ·) (eqChar_congr hm ((Int.ModEq.refl _).mul
      (eval_congr f ((Int.ModEq.refl _).mul (he x k)) (he y l))))
  let g := fun z : ℝ × ℝ => ((Υ (z.1 / X) * Υ (z.2 / X) : ℝ) : ℂ) *
    eChar (β * evalReal f z.1 z.2)
  obtain ⟨hg, hs⟩ : ContDiff ℝ 3 g ∧ HasCompactSupport g := by
    simpa only [zero_mul, sub_zero] using phase_regular f Υ hX β 0 0
  have H := poisson_twist g hg hs (by positivity : 0 < (d : ℝ) * u)
    (by positivity : 0 < (u : ℝ)) hm w hw
  refine (Eq.mp (congrArg (HasSum _) ?_) H).congr_fun ?_
  · refine finsum_congr fun z => ?_
    dsimp only [g, w]
    rw [← phase_factor f hu hq, Int.cast_mul, mul_right_comm (d : ℝ) (u : ℝ),
      mul_comm (u : ℝ) (z.2 : ℝ)]
    ring
  · intro n
    simp only [Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_natCast,
      mul_assoc (d : ℂ), ← sq]
    have hJ (ξ η : ℝ) : Jf f Υ X β ξ η =
        ∫ z : ℝ × ℝ, g z * eChar (-(ξ * z.1 + η * z.2)) := by
      rw [Jf]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      dsimp only [g]
      rw [mul_assoc, ← char_add, sub_sub, sub_eq_add_neg]
    rw [hJ]
    simp only [w, eqChar_add, mul_assoc]

end Poisson

/-- Paper: §7, Lemma 7.1, eq. (7.4), p. 41 (even $u$ case).
For $X > 0$, $u \ge 1$ even, $q \ge 1$, $r \in \mathbb{Z}$, and $\beta \in \mathbb{R}$,
two-dimensional Poisson summation on residue classes modulo $q_0 = q / (u^2, q)$ yields
$$\widehat{\mathcal{R}}_{f, u}\Big(\frac{r}{q} + \beta\Big) =
\frac{1}{u^2} \sum_{n, m \in \mathbb{Z}}
\mathcal{J}_f\Big(X, \beta; \frac{n}{u q_0}, \frac{m}{u q_0}\Big)
\mathcal{S}_f(q_0, r u_0; n, m),$$
stated with `HasSum` on $\mathbb{Z} \times \mathbb{Z}$ so absolute/unconditional convergence is
part of the claim. -/
theorem lemma_7_1_even (f : Sec5b.BinaryQuadForm) (Υ : Sec3.SmoothWeight)
    {X : ℝ} (hX : 0 < X) {u q : ℕ} (hu : 1 ≤ u) (heven : Even u) (hq : 1 ≤ q)
    (r : ℤ) (β : ℝ) :
    HasSum
      (fun nm : ℤ × ℤ =>
        (1 / ((u : ℂ) ^ 2)) *
          Jf f Υ X β ((nm.1 : ℝ) / ((u : ℝ) * (q0Val q u : ℝ)))
            ((nm.2 : ℝ) / ((u : ℝ) * (q0Val q u : ℝ))) *
          Sec5b.Sf f (q0Val q u) (r * (u0Val q u : ℤ)) nm.1 nm.2)
      (Rhat_fu f Υ X u ((r : ℝ) / (q : ℝ) + β)) := by
  rw [eq_7_2_even f Υ hX hu heven]
  simpa only [Int.cast_one, one_mul, Sec5b.Sf] using
    poisson_form f Υ hX hu hq r β 1 one_pos (fun _ => 1) (fun _ _ => rfl)

section

private theorem double_residue (f : Sec5b.BinaryQuadForm) {m : ℕ} (hm : 1 ≤ m)
    (ho : Odd m) (a n t : ℤ) :
    (1 / (m : ℂ) ^ 2) * ∑ k ∈ Finset.range m, ∑ l ∈ Finset.range m,
      eqChar m (a * f.eval (2 * k) l + n * k + t * l) =
      Sec5b.Sf f m (4 * a) n (2 * t) := by
  let g := fun x : ℕ => (2 * x)%m
  have hmem (x : ℕ) (_ : x ∈ Finset.range m) : g x ∈ Finset.range m :=
    Finset.mem_range.mpr (Nat.mod_lt _ hm)
  have hi : Set.InjOn g (Finset.range m : Set ℕ) := by
    intro x hx y hy he
    have hxy : x % m = y % m := Nat.ModEq.cancel_left_of_coprime
      (Nat.coprime_two_right.mpr ho).gcd_eq_one (show 2 * x ≡ 2 * y [MOD m] from he)
    rwa [Nat.mod_eq_of_lt (Finset.mem_range.mp hx), Nat.mod_eq_of_lt (Finset.mem_range.mp hy)] at hxy
  have hs := Finset.surjOn_of_injOn_of_card_le g hmem hi le_rfl
  rw [Sec5b.Sf]
  apply congrArg (fun z : ℂ => 1 / (m : ℂ) ^ 2 * z)
  refine Finset.sum_congr rfl fun k _ => Eq.symm (Finset.sum_nbij g hmem hi hs fun l _ => ?_)
  apply eqChar_congr hm
  have hl : 2 * (l : ℤ) ≡ (g l : ℤ) [ZMOD (m : ℤ)] := by
    have hh : ((2 * l : ℕ) : ℤ) ≡ (g l : ℤ) [ZMOD (m : ℤ)] :=
      Int.natCast_modEq_iff.mpr (Nat.mod_modEq _ _).symm
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hh
  have e := ((Int.ModEq.refl a).mul (eval_congr f (Int.ModEq.refl (2 * (k : ℤ))) hl)).add
    (Int.ModEq.refl (n * k))
  refine Int.ModEq.trans ?_ (e.add ((Int.ModEq.refl t).mul hl))
  apply congrArg (fun z : ℤ => z % (m : ℤ))
  simp only [Sec5b.BinaryQuadForm.eval]
  ring

end

/-- Paper: §7, Lemma 7.1, pp. 40–41 (odd $u$, odd $q_0$ case — omitted on p. 40 with
"the other case being handled similarly"; needed for the main term $u = 1$ and all odd $u$).
For $u$ odd and $q_0 = q / (u^2, q)$ odd, changing $\ell \mapsto 2\ell \bmod q_0$ reduces the
exponential sum over $f(2k, \ell)$ to $\mathcal{S}_f(q_0, 4 r u_0; n, 2m)$ (preserving
coprimality with $q_0$ and primitivity of $f$ for `Sec5b.lemma5_5_odd`):
$$\widehat{\mathcal{R}}_{f, u}\Big(\frac{r}{q} + \beta\Big) =
\frac{1}{2 u^2} \sum_{n, m \in \mathbb{Z}}
\mathcal{J}_f\Big(X, \beta; \frac{n}{2 u q_0}, \frac{m}{u q_0}\Big)
\mathcal{S}_f(q_0, 4 r u_0; n, 2m).$$ -/
theorem lemma_7_1_odd_odd (f : Sec5b.BinaryQuadForm) (Υ : Sec3.SmoothWeight)
    {X : ℝ} (hX : 0 < X) {u q : ℕ} (hodd_u : Odd u) (hq : 1 ≤ q)
    (hodd_q0 : Odd (q0Val q u)) (r : ℤ) (β : ℝ) :
    HasSum
      (fun nm : ℤ × ℤ =>
        (1 / (2 * (u : ℂ) ^ 2)) *
          Jf f Υ X β ((nm.1 : ℝ) / (2 * (u : ℝ) * (q0Val q u : ℝ)))
            ((nm.2 : ℝ) / ((u : ℝ) * (q0Val q u : ℝ))) *
          Sec5b.Sf f (q0Val q u) (4 * r * (u0Val q u : ℤ)) nm.1 (2 * nm.2))
      (Rhat_fu f Υ X u ((r : ℝ) / (q : ℝ) + β)) := by
  rw [eq_7_2_odd f Υ hX hodd_u]
  have hm := (reducedParams_spec hq hodd_u.pos).2.2.1
  have h := poisson_form f Υ hX hodd_u.pos hq r β 2 (by decide) (fun _ => 1) (fun _ _ => rfl)
  simpa only [Int.cast_ofNat, one_mul, double_residue f hm hodd_q0, ← mul_assoc 4 r] using h

section

private theorem parity_char {m : ℕ} (hm : 1 ≤ m) (he : Even m) (k : ℤ) :
    (if (2 : ℤ) ∣ k then (1 : ℂ) else 0) =
      1 / 2 * (1 + eqChar m (((m / 2 : ℕ) : ℤ) * k)) := by
  have h : 2 * ((m / 2 : ℕ) : ℝ) = m := by exact_mod_cast Nat.mul_div_cancel' he.two_dvd
  have e : eqChar m (((m / 2 : ℕ) : ℤ) * k) = eqChar 2 k := by
    rw [eqChar, eqChar, Int.cast_mul, Int.cast_natCast, Nat.cast_ofNat]
    congr 1
    rw [div_eq_div_iff (by positivity) (by norm_num)]
    linear_combination (k : ℝ) * h
  rw [e]
  split
  · rw [eqChar_congr (by decide : 1 ≤ 2) (show k ≡ 0 [ZMOD (2 : ℕ)] by
      rw [Int.modEq_iff_dvd]; omega)]
    norm_num [eqChar, eChar]
  · rw [eqChar_congr (by decide : 1 ≤ 2) (show k ≡ 1 [ZMOD (2 : ℕ)] by
      rw [Int.modEq_iff_dvd]; omega)]
    have h1 : eqChar 2 1 = -1 := by
      rw [eqChar, eChar, ← Complex.exp_pi_mul_I]
      push_cast
      congr 1
      ring
    rw [h1]
    ring

private theorem even_residue (f : Sec5b.BinaryQuadForm) {m : ℕ} (hm : 1 ≤ m)
    (he : Even m) (a n t : ℤ) :
    (1 / (m : ℂ) ^ 2) * ∑ k ∈ Finset.range m, ∑ l ∈ Finset.range m,
      (if (2 : ℤ) ∣ (k : ℤ) then (1 : ℂ) else 0) *
      eqChar m (a * f.eval k l + n * k + t * l) =
      (1 / 2 : ℂ) * (Sec5b.Sf f m a n t + Sec5b.Sf f m a (n + ↑(m / 2 : ℕ)) t) := by
  simp only [Sec5b.Sf, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [parity_char hm he]
  simp only [add_mul, eqChar_add]
  ring

private theorem even_finsum (G : ℤ × ℤ → ℂ) :
    (∑ᶠ z : ℤ × ℤ, (if (2 : ℤ) ∣ z.1 then (1 : ℂ) else 0) * G z) =
      ∑ᶠ z : ℤ × ℤ, G (2 * z.1, z.2) := by
  classical
  let g := fun z : ℤ × ℤ => (2 * z.1, z.2)
  have hi : Function.Injective g := fun _ _ h =>
    let h₂ := congrArg Prod.snd h
    Prod.ext (mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) (congrArg Prod.fst h)) h₂
  refine Eq.trans ?_ (finsum_mem_range (f := G) hi)
  refine finsum_congr fun z => ?_
  have h : z ∈ Set.range g ↔ (2 : ℤ) ∣ z.1 := by
    constructor
    · rintro ⟨x, rfl⟩
      exact dvd_mul_right _ _
    · rintro ⟨x, hx⟩
      exact ⟨(x, z.2), Prod.ext hx.symm rfl⟩
  rw [finsum_eq_if, h]
  split_ifs <;> simp only [one_mul, zero_mul]

end

/-- Paper: §7, Lemma 7.1, pp. 40–41 (odd $u$, even $q_0$ case — omitted on p. 40 with
"the other case being handled similarly"; needed for the main term $u = 1$ and all odd $u$).
For $u$ odd and $q_0 = q / (u^2, q)$ even, detecting $2 \mid x$ via
$\mathbf{1}_{2 \mid k} = \frac{1}{2}(1 + e_{q_0}((q_0 / 2) k))$ on residue classes modulo $q_0$
gives
$$\widehat{\mathcal{R}}_{f, u}\Big(\frac{r}{q} + \beta\Big) =
\frac{1}{u^2} \sum_{n, m \in \mathbb{Z}}
\mathcal{J}_f\Big(X, \beta; \frac{n}{u q_0}, \frac{m}{u q_0}\Big) \cdot
\frac{1}{2}\Big(\mathcal{S}_f(q_0, r u_0; n, m) +
\mathcal{S}_f\big(q_0, r u_0; n + q_0 / 2, m\big)\Big).$$ -/
theorem lemma_7_1_odd_even (f : Sec5b.BinaryQuadForm) (Υ : Sec3.SmoothWeight)
    {X : ℝ} (hX : 0 < X) {u q : ℕ} (hodd_u : Odd u) (hq : 1 ≤ q)
    (heven_q0 : Even (q0Val q u)) (r : ℤ) (β : ℝ) :
    HasSum
      (fun nm : ℤ × ℤ =>
        (1 / ((u : ℂ) ^ 2)) *
          Jf f Υ X β ((nm.1 : ℝ) / ((u : ℝ) * (q0Val q u : ℝ)))
            ((nm.2 : ℝ) / ((u : ℝ) * (q0Val q u : ℝ))) *
          ((1 / 2 : ℂ) *
            (Sec5b.Sf f (q0Val q u) (r * (u0Val q u : ℤ)) nm.1 nm.2 +
              Sec5b.Sf f (q0Val q u) (r * (u0Val q u : ℤ))
                (nm.1 + ((q0Val q u / 2 : ℕ) : ℤ)) nm.2)))
      (Rhat_fu f Υ X u ((r : ℝ) / (q : ℝ) + β)) := by
  have hm := (reducedParams_spec hq hodd_u.pos).2.2.1
  have hd : (2 : ℤ) ∣ (q0Val q u : ℤ) := by exact_mod_cast heven_q0.two_dvd
  have h := poisson_form f Υ hX hodd_u.pos hq r β 1 one_pos
    (fun x => if (2 : ℤ) ∣ x then 1 else 0)
    (fun x k => by simp only [dvd_add_right (dvd_mul_of_dvd_right hd x)])
  rw [eq_7_2_odd f Υ hX hodd_u]
  simp only [Int.cast_one, one_mul, even_residue f hm heven_q0, even_finsum, Int.cast_mul,
    Int.cast_ofNat] at h
  exact h

/-! ### 3. Oscillatory integral bounds (7.7)–(7.8) and Proposition 7.2 (7.6) -/

/-- Paper: §7, eq. (7.8), p. 42 (trivial bound on $\mathcal{J}_f$).
For every $X > 0$, $|\mathcal{J}_f(X, \beta; \xi, \eta)| \le X^2$ (since $\Upsilon \ge 0$
has unit integral). -/
theorem norm_Jf_le_sq (f : Sec5b.BinaryQuadForm) (Υ : Sec3.SmoothWeight)
    {X : ℝ} (hX : 0 < X) (β ξ η : ℝ) :
    ‖Jf f Υ X β ξ η‖ ≤ X ^ 2 := by
  rw [Jf]
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
  simp only [norm_mul, char_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Υ.nonneg _), weight_mass Υ hX, le_refl]

section Stationary
open MeasureTheory FourierTransform
open scoped ContDiff Real ComplexConjugate

private theorem compact_iterated_int {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g)
    (n : ℕ) : Integrable (iteratedDeriv n g) := by
  apply (hg.continuous_iteratedDeriv n (by simp)).integrable_of_hasCompactSupport
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using hs
  | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv

-- Bound the integral of each product derivative uniformly in the shift. Use the
-- supremum norm for the translated factor and integrate the other factor.
private theorem translated_bound {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g)
    (n : ℕ) :
    ∃ B : ℝ, ∀ t : ℝ, (∫ x, ‖iteratedDeriv n ((fun y => g (y + t)) * g) x‖) ≤ B := by
  obtain ⟨C, _, hc⟩ := hs.exists_bound_iteratedFDeriv hg n
  let b := fun x : ℝ => ∑ i ∈ Finset.range (n + 1),
    (n.choose i : ℝ) * C * ‖iteratedDeriv (n - i) g x‖
  have hb : Integrable b := integrable_finsetSum _ fun i _ =>
    (compact_iterated_int hg hs (n - i)).norm.const_mul _
  refine ⟨∫ x, b x, fun t => ?_⟩
  have ht : ContDiff ℝ ∞ (fun y => g (y + t)) := by fun_prop
  refine integral_mono (compact_iterated_int (ht.mul hg) hs.mul_left n).norm hb fun x => ?_
  rw [iteratedDeriv_mul (ht.of_le (by simp)).contDiffAt (hg.of_le (by simp)).contDiffAt]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [norm_mul, norm_mul, Complex.norm_natCast, iteratedDeriv_comp_add_const]
  gcongr
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact hc i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) _

private theorem corr_fourier_bound (Υ : Sec3.SmoothWeight) :
    ∃ B : ℝ, 0 < B ∧ ∀ t u : ℝ,
      ‖∫ x : ℝ, ((Υ (x + t) * Υ x : ℝ) : ℂ) * eChar (u * x)‖ ≤ B * (1 + u ^ 2)⁻¹ := by
  let g := fun x : ℝ => (Υ x : ℂ)
  have hg : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp Υ.contDiff
  have hs : HasCompactSupport g := by
    refine HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun x hx =>
      Υ.tsupport_subset (subset_tsupport _ (Function.mem_support.mpr ?_))
    simpa only [g, Function.mem_support, ne_eq, Complex.ofReal_eq_zero] using hx
  obtain ⟨B₁, h₁⟩ := translated_bound hg hs 0
  obtain ⟨B₂, h₂⟩ := translated_bound hg hs 2
  let B := B₁ + (4 * π ^ 2)⁻¹ * B₂
  refine ⟨max 1 B, lt_of_lt_of_le one_pos (le_max_left _ _), fun t u => ?_⟩
  let f := (fun y => g (y + t)) * g
  have hf : ContDiff ℝ ∞ f := (show ContDiff ℝ ∞ (fun y => g (y + t)) by fun_prop).mul hg
  have h := Real.one_add_sq_mul_norm_fourier_le (hf.of_le (by norm_num))
    (fun k _ => compact_iterated_int hf hs.mul_left k) (-u)
  rw [neg_sq] at h
  have he : 𝓕 f (-u) = ∫ x : ℝ, ((Υ (x + t) * Υ x : ℝ) : ℂ) * eChar (u * x) := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [f, g, Pi.mul_apply, smul_eq_mul, eChar]
    push_cast
    rw [mul_comm (Complex.exp _)]
    congr 2
    ring
  rw [← he, ← div_eq_mul_inv, le_div_iff₀' (by positivity)]
  refine h.trans (le_trans ?_ (le_max_right _ _))
  exact add_le_add (by simpa only [iteratedDeriv_zero] using h₁ t)
    (mul_le_mul_of_nonneg_left (h₂ t) (by positivity))

-- In the squared norm, change the first variable to the difference of the two
-- variables. For a quadratic phase the resulting phase is linear in x.
private theorem square_integral (G : ℝ × ℝ → ℂ) (hg : Integrable G) :
    ‖∫ x, G x‖ ^ 2 = ‖∫ t, ∫ x, G (x + t) * conj (G x)‖ := by
  have hc : Integrable (fun x => conj (G x)) := hg.mono
    (Complex.continuous_conj.comp_aestronglyMeasurable hg.1)
    (Filter.Eventually.of_forall fun _ => (Complex.norm_conj _).le)
  have hi := hg.mul_prod hc
  have : (volume (α := ℝ × ℝ)).IsAddRightInvariant := by
    rw [Measure.volume_eq_prod]; infer_instance
  have hp := measurePreserving_add_prod (volume (α := ℝ × ℝ)) volume
  have hj : Integrable (fun z : (ℝ × ℝ) × ℝ × ℝ => G (z.1 + z.2) * conj (G z.2))
      (volume.prod volume) := (hp.integrable_comp hi.aestronglyMeasurable).mpr hi
  have he := integral_map hp.measurable.aemeasurable
    (f := fun z => G z.1 * conj (G z.2)) (by rw [hp.map_eq]; exact hi.aestronglyMeasurable)
  rw [hp.map_eq, integral_prod_mul G (fun x => conj (G x)), integral_conj,
    integral_prod _ hj] at he
  conv_rhs =>
    enter [1, 2, t, 2, x]
    rw [add_comm x t]
  rw [← he, norm_mul, Complex.norm_conj, sq]

-- The linear change of frequencies contributes the inverse determinant. The
-- remaining integral factors into two copies of the Cauchy integral.
private theorem linear_decay_integral (a b c B : ℝ) (hd : 0 < a * c - b ^ 2) (F : ℝ × ℝ → ℂ)
    (hf : ∀ t : ℝ × ℝ, ‖F t‖ ≤
      B * (1 + (a * t.1 + b * t.2) ^ 2)⁻¹ * (B * (1 + (b * t.1 + c * t.2) ^ 2)⁻¹)) :
    ‖∫ x, F x‖ ≤ (B * π) ^ 2 / (a * c - b ^ 2) := by
  let L := Matrix.toLin' !![a, b; b, c]
  have hl : LinearMap.det L = a * c - b ^ 2 := by
    rw [LinearMap.det_toLin', Matrix.det_fin_two_of, sq]
  let g := fun x : ℝ => B * (1 + x ^ 2)⁻¹
  let H := fun z : Fin 2 → ℝ => g (z 0) * g (z 1)
  have hg : Integrable g := integrable_inv_one_add_sq.const_mul B
  have hp := volume_preserving_finTwoArrow ℝ
  have hi : Integrable H := (hp.integrable_comp (hg.mul_prod hg).aestronglyMeasurable).mpr
    (hg.mul_prod hg)
  have hm := Measure.map_linearMap_addHaar_eq_smul_addHaar volume
    (f := L) (hl.symm ▸ hd.ne')
  have hj : Integrable H (Measure.map L volume) := by
    rw [hm]
    exact hi.smul_measure ENNReal.ofReal_ne_top
  have hm' := L.continuous_of_finiteDimensional.measurable.aemeasurable (μ := volume)
  rw [← hp.integral_comp' F]
  refine (norm_integral_le_of_norm_le ((integrable_map_measure hj.1 hm').mp hj)
    (Filter.Eventually.of_forall fun z => ?_)).trans ?_
  · simp only [Function.comp_apply, H, L, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, g]
    exact hf (z 0, z 1)
  · have hH : ∫ z, H z = (B * π) ^ 2 := by
      have e := hp.integral_comp' (fun z => g z.1 * g z.2)
      rw [Measure.volume_eq_prod, integral_prod_mul g g] at e
      have eg : ∫ x, g x = B * π := by
        rw [show g = fun x => B * (1 + x ^ 2)⁻¹ from rfl, integral_const_mul, integral_univ_inv_one_add_sq]
      rw [eg, ← sq] at e
      exact e
    simp only [Function.comp_apply, ← integral_map hm' hj.1, hm, integral_smul_measure,
      ENNReal.toReal_ofReal (inv_pos.mpr hd).le, hl, abs_of_pos (inv_pos.mpr hd), smul_eq_mul,
      hH, inv_mul_eq_div, le_refl]

private theorem Jf_scale_norm (f : Sec5b.BinaryQuadForm) (Υ : Sec3.SmoothWeight)
    {X : ℝ} (hX : 0 < X) (β ξ η : ℝ) :
    ‖Jf f Υ X β ξ η‖ = X ^ 2 * ‖Jf f Υ 1 (β * X ^ 2) (ξ * X) (η * X)‖ := by
  let g := fun p : ℝ × ℝ =>
    ((Υ (p.1 / X) * Υ (p.2 / X) : ℝ) : ℂ) *
      eChar (β * evalReal f p.1 p.2 - ξ * p.1 - η * p.2)
  obtain ⟨hc, hs⟩ : ContDiff ℝ 3 g ∧ HasCompactSupport g := phase_regular f Υ hX β ξ η
  have he := rect_integral g hc.continuous hs hX hX 0 0
  have he' : Jf f Υ 1 (β * X ^ 2) (ξ * X) (η * X) =
      (X : ℂ)⁻¹ * ((X : ℂ)⁻¹ * Jf f Υ X β ξ η) := by
    refine Eq.trans ?_ he
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    dsimp only [g]
    rw [add_zero, add_zero, mul_div_cancel_left₀ _ hX.ne', mul_div_cancel_left₀ _ hX.ne',
      div_one, div_one, evalReal_scale]
    simp only [mul_assoc]
  rw [he', norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hX]
  field_simp

private theorem char_conj (a : ℝ) : conj (eChar a) = eChar (-a) := by
  simp only [eChar, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat,
    Complex.ofReal_neg, mul_neg, neg_mul]

private theorem corr_factor (f : Sec5b.BinaryQuadForm) (Υ : Sec3.SmoothWeight)
    (β ξ η : ℝ) (t : ℝ × ℝ) :
    let G := fun x : ℝ × ℝ => ((Υ x.1 * Υ x.2 : ℝ) : ℂ) *
      eChar (β * evalReal f x.1 x.2 - ξ * x.1 - η * x.2)
    let H := fun (t u x : ℝ) => ((Υ (x + t) * Υ x : ℝ) : ℂ) * eChar (u * x)
    ‖∫ x, G (x + t) * conj (G x)‖ =
      ‖∫ x, H t.1 (2 * β * f.A * t.1 + 2 * β * f.B * t.2) x‖ *
      ‖∫ x, H t.2 (2 * β * f.B * t.1 + 2 * β * f.C * t.2) x‖ := by
  intro G H
  let c := β * evalReal f t.1 t.2 - ξ * t.1 - η * t.2
  let F₁ := H t.1 (2 * β * f.A * t.1 + 2 * β * f.B * t.2)
  let F₂ := H t.2 (2 * β * f.B * t.1 + 2 * β * f.C * t.2)
  have he : (∫ x, G (x + t) * conj (G x)) =
      eChar c * ((∫ x, F₁ x) * ∫ x, F₂ x) := by
    rw [← integral_prod_mul F₁ F₂, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [G, F₁, F₂, H, Prod.fst_add, Prod.snd_add, map_mul, Complex.conj_ofReal, char_conj,
      Complex.ofReal_mul]
    have hp : eChar (β * evalReal f (x.1 + t.1) (x.2 + t.2) - ξ * (x.1 + t.1) - η * (x.2 + t.2)) *
        eChar (-(β * evalReal f x.1 x.2 - ξ * x.1 - η * x.2)) =
        eChar c * (eChar ((2 * β * f.A * t.1 + 2 * β * f.B * t.2) * x.1) *
          eChar ((2 * β * f.B * t.1 + 2 * β * f.C * t.2) * x.2)) := by
      simp only [← char_add]
      congr 1
      simp only [evalReal, c]
      ring
    rw [mul_mul_mul_comm, hp]
    ring
  rw [he, norm_mul, char_norm, one_mul, norm_mul]

-- For each translation the correlation factors into two Fourier transforms.
-- The determinant of the frequency map is β² times the absolute discriminant.
private theorem stationary_unit (Υ : Sec3.SmoothWeight) :
    ∃ B : ℝ, 0 < B ∧ ∀ (f : Sec5b.BinaryQuadForm), f.IsPosDef →
      ∀ (β ξ η : ℝ), β ≠ 0 →
        ‖Jf f Υ 1 β ξ η‖ * (|β| * Real.sqrt |(f.disc : ℝ)|) ≤ B := by
  obtain ⟨B, hB, h⟩ := corr_fourier_bound Υ
  refine ⟨B * π, by positivity, fun f hf β ξ η hβ => ?_⟩
  have hd : 0 < (f.det : ℝ) := by exact_mod_cast hf.2
  have he : (f.disc : ℝ) = -4 * (f.det : ℝ) := by
    simp only [Sec5b.BinaryQuadForm.disc, Sec5b.BinaryQuadForm.det]
    push_cast
    ring
  have hp : 0 < |(f.disc : ℝ)| := by rw [he]; positivity
  have heq : 2 * β * f.A * (2 * β * f.C) - (2 * β * f.B) ^ 2 = (|β| * Real.sqrt |(f.disc : ℝ)|) ^ 2 := by
    rw [mul_pow |β|, sq_abs, Real.sq_sqrt hp.le, he, abs_of_neg (by linarith)]
    simp only [Sec5b.BinaryQuadForm.det]
    push_cast
    ring
  have hpos : 0 < (|β| * Real.sqrt |(f.disc : ℝ)|) ^ 2 := by positivity
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, ← le_div_iff₀ hpos, ← heq]
  let G := fun x : ℝ × ℝ => ((Υ x.1 * Υ x.2 : ℝ) : ℂ) *
    eChar (β * evalReal f x.1 x.2 - ξ * x.1 - η * x.2)
  have hi : Integrable G := by simpa only [div_one] using phase_integrable f Υ one_pos β ξ η
  have hJ : Jf f Υ 1 β ξ η = ∫ x, G x := by simp only [Jf, div_one, G]
  rw [hJ, square_integral G hi]
  apply linear_decay_integral _ _ _ _ (heq.symm ▸ hpos)
  intro t
  rw [corr_factor f Υ β ξ η t]
  exact mul_le_mul (h _ _) (h _ _) (norm_nonneg _) (by positivity)

end Stationary

/-- Paper: §7, eq. (7.8), p. 42 (2D quadratic stationary phase bound on $\mathcal{J}_f$).
For any fixed smooth weight $\Upsilon$, there exists $C = C(\Upsilon) > 0$ such that for every
positive-definite binary quadratic form $f$, every $X > 0$, every $\beta \neq 0$, and all
$\xi, \eta \in \mathbb{R}$,
$$|\mathcal{J}_f(X, \beta; \xi, \eta)| \le
C \min\Big(X^2, \frac{1}{|\beta| \cdot |\operatorname{discr}(f)|^{1/2}}\Big).$$
Guarded by `β ≠ 0` (to avoid `1 / 0 = 0`) and `f.IsPosDef` (so $|\operatorname{discr}(f)| = 4 \det f > 0$).
Deviation: The implicit constant may also depend on the fixed smooth weight Υ (E-701; see
Printed.prop_7_2_false and Printed.eq_7_8_false in Sec7_Printed). -/
theorem norm_Jf_le_stationary (Υ : Sec3.SmoothWeight) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : Sec5b.BinaryQuadForm), f.IsPosDef →
      ∀ {X : ℝ}, 0 < X → ∀ {β : ℝ}, β ≠ 0 → ∀ (ξ η : ℝ),
        ‖Jf f Υ X β ξ η‖ ≤ C * min (X ^ 2) (1 / (|β| * Real.sqrt |(f.disc : ℝ)|)) := by
  obtain ⟨B, hB, h⟩ := stationary_unit Υ
  refine ⟨max 1 B, by positivity, fun f hf X hX β hβ ξ η => ?_⟩
  rw [mul_min_of_nonneg _ _ (by positivity)]
  refine le_min ((norm_Jf_le_sq f Υ hX β ξ η).trans (le_mul_of_one_le_left
    (sq_nonneg _) (le_max_left _ _))) ?_
  have hd : (f.disc : ℝ) ≠ 0 := by
    have hp := hf.2
    simp only [Sec5b.BinaryQuadForm.det, Sec5b.BinaryQuadForm.disc] at hp ⊢
    exact_mod_cast (by omega : 4 * (f.B ^ 2 - f.A * f.C) ≠ 0)
  rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity), Jf_scale_norm f Υ hX]
  have hh := h f hf (β * X ^ 2) (ξ * X) (η * X) (by positivity)
  rw [abs_mul, abs_of_nonneg (sq_nonneg X)] at hh
  exact le_trans (by linarith only [hh] : _ ≤ B) (le_max_right _ _)

section Nonstationary
open MeasureTheory

private theorem phase_line_bound (Υ : Sec3.SmoothWeight) (K : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ t s : ℝ, t ≠ 0 → 8 * |s| ≤ |t| →
      ‖∫ r, eChar (t * r - s * r ^ 2) * (Υ r : ℂ)‖ ≤ B / |t| ^ K := by
  let g := fun x : ℝ => (Υ x : ℂ)
  have hg : ContDiff ℝ K g := Complex.ofRealCLM.contDiff.comp (Υ.contDiff.of_le (by simp))
  have hs : tsupport g ⊆ Set.Icc (-2) 2 := by
    refine (closure_minimal (fun x hx => ?_) isClosed_Icc)
    have hx' : Υ x ≠ 0 := by simpa only [Function.mem_support, g, ne_eq, Complex.ofReal_eq_zero] using hx
    have h := Υ.tsupport_subset (subset_tsupport _ (Function.mem_support.mpr hx'))
    exact ⟨le_trans (by norm_num : (-2 : ℝ) ≤ 1) h.1, h.2⟩
  obtain ⟨B, hB, h⟩ := TauCeti.exists_norm_integral_cexp_mul_le_of_mul_abs_le hg
    (by norm_num : (0 : ℝ) < 2) hs
  refine ⟨B + 1, by positivity, fun t s ht hts => ?_⟩
  have e (x : ℝ) : eChar x = Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) := by
    rw [eChar]
    push_cast
    congr 1
    ring
  simp_rw [e]
  refine (h t s ht (by linarith)).trans ?_
  rw [div_eq_mul_inv]
  gcongr
  linarith

private theorem nonstat_y (Υ : Sec3.SmoothWeight) (K : ℕ) {B : ℝ} (hB : 0 < B)
    (h : ∀ t s : ℝ, t ≠ 0 → 8 * |s| ≤ |t| →
      ‖∫ r, eChar (t * r - s * r ^ 2) * (Υ r : ℂ)‖ ≤ B / |t| ^ K)
    (f : Sec5b.BinaryQuadForm) {β ξ η M : ℝ}
    (hb : |(f.B : ℝ)| ≤ M) (hc : |(f.C : ℝ)| ≤ M)
    (he : 16 * |β| * M ≤ |η|) (hp : 0 < |η|) :
    ‖Jf f Υ 1 β ξ η‖ ≤ B * 2 ^ K / |η| ^ K := by
  have hi := Υ.contDiff.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      (Set.Subset.trans (subset_tsupport _) Υ.tsupport_subset)) (μ := volume)
  rw [Jf_eq_iterated f Υ one_pos]
  simp only [div_one]
  refine (norm_integral_le_of_norm_le (hi.mul_const (B * 2 ^ K / |η| ^ K))
    (Filter.Eventually.of_forall fun x => ?_)).trans (by rw [integral_mul_const, Υ.integral_eq_one, one_mul])
  by_cases hx : Υ x = 0
  · simp [hx]
  have hx' := Υ.tsupport_subset (subset_tsupport _ (Function.mem_support.mpr hx))
  have hx2 : |x| ≤ 2 := abs_le.mpr ⟨by linarith [hx'.1], hx'.2⟩
  let t := β * 2 * f.B * x - η
  let s := -(β * f.C)
  have hm := (abs_nonneg _).trans hb
  have ht : |η| / 2 ≤ |t| := by
    have hh : |β * 2 * f.B * x| ≤ |β| * 2 * M * 2 := by
      simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      gcongr
    dsimp only [t]
    linarith [abs_sub_abs_le_abs_sub η (β * 2 * f.B * x), abs_sub_comm η (β * 2 * f.B * x)]
  have hs : 8 * |s| ≤ |t| := by
    dsimp only [s]
    rw [abs_neg, abs_mul]
    linarith [mul_le_mul_of_nonneg_left hc (abs_nonneg β)]
  have eq (y : ℝ) :
      ((Υ x * Υ y : ℝ) : ℂ) * eChar (β * evalReal f x y - ξ * x - η * y) =
        ((Υ x : ℂ) * eChar (β * f.A * x ^ 2 - ξ * x)) * (eChar (t * y - s * y ^ 2) * (Υ y : ℂ)) := by
    rw [Complex.ofReal_mul, show β * evalReal f x y - ξ * x - η * y =
      β * f.A * x ^ 2 - ξ * x + (t * y - s * y ^ 2) by simp only [t, s, evalReal]; ring, char_add]
    ring
  simp_rw [eq, integral_const_mul, norm_mul, char_norm, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Υ.nonneg x)]
  apply mul_le_mul_of_nonneg_left _ (Υ.nonneg x)
  refine (h t s (abs_pos.mp (by linarith)) hs).trans ?_
  rw [← div_div_eq_mul_div, ← div_pow]
  gcongr

private theorem swap_Jf (f : Sec5b.BinaryQuadForm) (Υ : Sec3.SmoothWeight) (β ξ η : ℝ) :
    Jf f Υ 1 β ξ η = Jf ⟨f.C, f.B, f.A⟩ Υ 1 β η ξ := by
  rw [Jf, Jf, Measure.volume_eq_prod, ← integral_prod_swap]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  simp only [evalReal, Prod.fst_swap, Prod.snd_swap]
  rw [mul_comm (Υ _)]
  congr 2
  ring

end Nonstationary

/-- Paper: §7, eq. (7.7), p. 42 (non-stationary phase decay of $\mathcal{J}_f$ outside the bulk).
For any fixed smooth weight $\Upsilon$ and integration-by-parts order $K \in \mathbb{N}$, there
exists $C = C(\Upsilon, K) > 0$ such that whenever $|A|, |B|, |C| \le M_{\mathrm{grad}}$ and
$\max(|\xi|, |\eta|) \ge 16 |\beta| X M_{\mathrm{grad}}$ with $\max(|\xi|, |\eta|) > 0$,
$$|\mathcal{J}_f(X, \beta; \xi, \eta)| \le C \frac{X^2}{(X \max(|\xi|, |\eta|))^K}.$$
This gives a decay estimate sufficient for eq. (7.7) after tail summation rather than asserting a
hard cutoff (which fails when $q \sim X$ in §8; see `E-701`). Reusable directly across §§7, 8, and 9. -/
theorem norm_Jf_nonstationary (Υ : Sec3.SmoothWeight) (K : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : Sec5b.BinaryQuadForm) {X β ξ η Mgrad : ℝ},
      0 < X → 0 ≤ Mgrad →
      |(f.A : ℝ)| ≤ Mgrad → |(f.B : ℝ)| ≤ Mgrad → |(f.C : ℝ)| ≤ Mgrad →
      16 * |β| * X * Mgrad ≤ max |ξ| |η| → 0 < max |ξ| |η| →
        ‖Jf f Υ X β ξ η‖ ≤ C * X ^ 2 / (X * max |ξ| |η|) ^ K := by
  obtain ⟨B, hB, h⟩ := phase_line_bound Υ K
  refine ⟨B * 2 ^ K, by positivity, fun f X β ξ η M hX _ ha hb hc he hp => ?_⟩
  rw [Jf_scale_norm f Υ hX, mul_comm (B * 2 ^ K), mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg X)
  have ht : 16 * |β * X ^ 2| * M ≤ X * max |ξ| |η| := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg X)]
    linarith [mul_le_mul_of_nonneg_left he hX.le]
  have hp' := mul_pos hX hp
  rcases le_total |ξ| |η| with hle | hle
  · have heq : X * max |ξ| |η| = |η * X| := by rw [max_eq_right hle, abs_mul, abs_of_pos hX, mul_comm]
    rw [heq] at ht hp' ⊢
    exact nonstat_y Υ K hB h f hb hc ht hp'
  · have heq : X * max |ξ| |η| = |ξ * X| := by rw [max_eq_left hle, abs_mul, abs_of_pos hX, mul_comm]
    rw [heq] at ht hp' ⊢
    rw [swap_Jf]
    exact nonstat_y Υ K hB h _ hb ha ht hp'

section Modes
open scoped Real

-- Group the integers into blocks of length u. The summable majorant has total
-- mass proportional to u in each coordinate.
private theorem block_weight :
    ∃ D : ℝ, 0 < D ∧ ∀ u : ℕ, 1 ≤ u → ∃ w : ℤ → ℝ,
      HasSum w (D * u) ∧ ∀ n : ℤ, (1 + ((n : ℝ) / u) ^ 2)⁻¹ ≤ w n := by
  let g := fun k : ℤ => (3 : ℝ) / (1 + (k : ℝ) ^ 2)
  have h : Summable g := by
    refine Summable.of_nonneg_of_le (fun i => by dsimp [g]; positivity) ?_
      (((Real.summable_one_div_int_pow.mpr (by decide : 1 < 2)).mul_left 3).add
        (hasSum_ite_eq (0 : ℤ) (3 : ℝ)).summable)
    intro i
    by_cases hi : i = 0
    · norm_num [hi, g]
    simp only [g, ite_eq_right hi, add_zero, mul_one_div]
    gcongr
    linarith
  have hp : 0 < ∑' k, g k := h.tsum_pos (fun i => by dsimp [g]; positivity) 0 (by norm_num [g])
  refine ⟨_, hp, fun u hu => ?_⟩
  have : NeZero u := ⟨by omega⟩
  let e := Int.divModEquiv u
  refine ⟨fun n => g (e n).1, ?_, fun n => ?_⟩
  · have hh := h.hasSum.mul (hasSum_fintype (fun _ : Fin u => (1 : ℝ)))
      (h.mul_of_nonneg (hasSum_fintype (fun _ : Fin u => (1 : ℝ))).summable
        (fun i => by dsimp [g]; positivity) (fun _ => zero_le_one))
    apply e.symm.hasSum_iff.mp
    simpa only [Function.comp_def, Equiv.apply_symm_apply, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one] using hh
  · obtain ⟨⟨k, l⟩, rfl⟩ := e.symm.surjective n
    simp only [e.apply_symm_apply]
    have he : (e.symm (k, l) : ℝ) / u = k + (l.val : ℝ) / u := by
      rw [show e.symm (k, l) = k * u + l.val from rfl]
      push_cast
      field_simp
    rw [he]
    have h1 : (l.val : ℝ) / u ≤ 1 := (div_le_one (by positivity)).mpr
      (by exact_mod_cast l.isLt.le)
    have h2 : 0 ≤ (l.val : ℝ) / u := by positivity
    dsimp only [g]
    rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg ((k : ℝ) + 2 * ((l.val : ℝ) / u)), sq_nonneg ((k : ℝ) + (l.val : ℝ) / u)]

-- Here R is q times the maximum frequency and Z is X times that frequency.
-- Outside the central range, fourth-order decay absorbs the two quadratic weights.
private theorem mode_decay {x y R Z b L A B W : ℝ}
    (hR : 0 ≤ R) (hZ : R ≤ Z) (hL : 1 ≤ L) (ha : 0 < A) (hb : 0 < B)
    (hx : |x| ≤ 2 * R) (hy : |y| ≤ 2 * R)
    (hn : 0 ≤ W) (hw : W ≤ A) (ht : L ≤ R → W * Z ^ 4 ≤ B * b) (ht' : b * R ≤ Z) :
    W ≤ ((A + B) * (1 + (2 * L) ^ 2) ^ 2) * ((1 + x ^ 2)⁻¹ * (1 + y ^ 2)⁻¹) := by
  rw [← mul_inv, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have hxy : (1 + x ^ 2) * (1 + y ^ 2) ≤ (1 + (2 * R) ^ 2) ^ 2 := by
    rw [sq (1 + _)]
    exact mul_le_mul (by nlinarith [sq_le_sq' (abs_le.mp hx).1 (abs_le.mp hx).2])
      (by nlinarith [sq_le_sq' (abs_le.mp hy).1 (abs_le.mp hy).2]) (by positivity) (by positivity)
  rcases le_total R L with h | h
  · exact mul_le_mul (hw.trans (le_add_of_nonneg_right hb.le)) (hxy.trans (by gcongr))
      (by positivity) (by positivity)
  have hr : 1 ≤ R := hL.trans h
  have hz : 1 ≤ Z := hr.trans hZ
  have hw' : W * R ^ 4 ≤ B := by
    apply le_of_mul_le_mul_left _ (by linarith : 0 < Z)
    calc
      _ = W * (Z * R ^ 3) * R := by ring
      _ ≤ W * Z ^ 4 * R := by rw [pow_succ' Z]; gcongr
      _ ≤ B * b * R := mul_le_mul_of_nonneg_right (ht h) hR
      _ ≤ _ := by rw [mul_assoc, mul_comm Z]; gcongr
  have hs : 1 + (2 * R) ^ 2 ≤ R ^ 2 * (1 + (2 * L) ^ 2) := by
    nlinarith [one_le_pow₀ hr (n := 2), one_le_pow₀ hL (n := 2)]
  have hm := hxy.trans (pow_le_pow_left₀ (by positivity) hs 2)
  rw [mul_pow, ← pow_mul] at hm
  refine (mul_le_mul_of_nonneg_left hm hn).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hw'.trans (le_add_of_nonneg_left ha.le)) (by positivity)

private theorem bulk_bound (Υ : Sec3.SmoothWeight) :
    ∃ A : ℝ, 0 < A ∧ ∀ F : Sec5b.ShiftedQuadForm, F.IsValid →
      ∀ {T X : ℝ}, 0 < T → 0 < X → T / 100 < F.shift → ∀ β ξ η : ℝ,
        |β| * ‖Jf F.form Υ X β ξ η‖ * T ≤ A := by
  obtain ⟨C, hC, h⟩ := norm_Jf_le_stationary Υ
  refine ⟨C * 50, by positivity, fun F hF T X hT hX ha β ξ η => ?_⟩
  by_cases hβ : β = 0
  · rw [hβ, abs_zero, zero_mul, zero_mul]; positivity
  have eq : √|(F.form.disc : ℝ)| = 2 * (F.shift : ℝ) := by
    rw [hF.disc_eq]
    push_cast
    rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_nonneg (sq_nonneg _),
      show 4 * (F.shift : ℝ) ^ 2 = (2 * (F.shift : ℝ)) ^ 2 by ring, Real.sqrt_sq (by linarith)]
  have hh := (h F.form hF.isPosDef hX hβ ξ η).trans
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le)
  have hf : 0 < (F.shift : ℝ) := by linarith
  rw [eq, ← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)] at hh
  nlinarith only [hh, mul_le_mul_of_nonneg_left (show T ≤ 50 * (2 * (F.shift : ℝ)) by linarith)
    (show 0 ≤ |β| * ‖Jf F.form Υ X β ξ η‖ by positivity)]

private theorem freq_bound {m q u : ℕ} (hm : 1 ≤ m) (hmq : m ≤ q)
    (hu : 1 ≤ u) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 2 * u) (n : ℤ) {R : ℝ}
    (h : |(n : ℝ) / (a * m)| ≤ R) : |(n : ℝ) / u| ≤ 2 * (q * R) := by
  have hR := (abs_nonneg _).trans h
  rw [abs_div, abs_of_pos (by positivity : 0 < a * m), div_le_iff₀ (by positivity)] at h
  rw [abs_div, abs_of_pos (by positivity : 0 < (u : ℝ)), div_le_iff₀ (by positivity)]
  calc
    _ ≤ R * (a * m) := h
    _ ≤ R * (2 * u * q) := by gcongr
    _ = _ := by ring

private theorem bound_J_modes (Υ : Sec3.SmoothWeight) {K : ℝ} (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ F : Sec5b.ShiftedQuadForm, F.IsValid →
      ∀ {T X : ℝ}, 0 < T → 0 < X → T / 100 < F.shift →
      |(F.form.A : ℝ)| ≤ K * T ∧ |(F.form.B : ℝ)| ≤ K * T ∧ |(F.form.C : ℝ)| ≤ K * T →
      ∀ {u q : ℕ}, 1 ≤ u → 1 ≤ q → (q : ℝ) ≤ X → ∀ {β : ℝ}, |β| ≤ 1 / (q * X * T) →
      ∀ {a : ℝ}, 0 < a → a ≤ 2 * u → ∀ n l : ℤ,
        |β| * ‖Jf F.form Υ X β (n / (a * q0Val q u)) (l / ((u : ℝ) * q0Val q u))‖ * T ≤
          C * ((1 + ((n : ℝ) / u) ^ 2)⁻¹ * (1 + ((l : ℝ) / u) ^ 2)⁻¹) := by
  obtain ⟨A, hA, h⟩ := bulk_bound Υ
  obtain ⟨B, hB, h'⟩ := norm_Jf_nonstationary Υ 4
  let L := max 1 (16 * K)
  refine ⟨(A + B) * (1 + (2 * L) ^ 2) ^ 2, by positivity,
    fun F hF T X hT hX ha hc u q hu hq hqX β hβ a hp ha' n l => ?_⟩
  let ξ := (n : ℝ) / (a * q0Val q u)
  let η := (l : ℝ) / ((u : ℝ) * q0Val q u)
  let R := max |ξ| |η|
  have hr : 0 ≤ R := (abs_nonneg ξ).trans (le_max_left _ _)
  obtain ⟨_, _, hm, hd, _⟩ := reducedParams_spec hq hu
  have hm' := Nat.le_of_dvd hq hd
  have he := (le_div_iff₀ (by positivity)).mp hβ
  have hq' : 0 < (q : ℝ) := by positivity
  refine mode_decay (b := |β| * X ^ 2 * T) (R := q * R) (Z := X * R) (by positivity)
    (by gcongr) (le_max_left _ _) hA hB
    (freq_bound hm hm' hu hp ha' n (le_max_left _ _))
    (freq_bound hm hm' hu (by positivity) (by linarith) l (le_max_right _ _))
    (by positivity) (h F hF hT hX ha β ξ η) ?_ ?_
  · intro hL
    have hp' : 0 < R := pos_of_mul_pos_right ((by dsimp [L]; positivity : 0 < L).trans_le hL) hq'.le
    have hg : 16 * |β| * X * (K * T) ≤ R := by
      apply le_of_mul_le_mul_left _ hq'
      linarith only [mul_le_mul_of_nonneg_left he hK.le, (le_max_right 1 (16 * K)).trans hL]
    have hJ := (le_div_iff₀ (by positivity : 0 < (X * R) ^ 4)).mp
      (h' F.form hX (by positivity) hc.1 hc.2.1 hc.2.2 hg hp')
    linarith only [mul_le_mul_of_nonneg_left hJ (by positivity : 0 ≤ |β| * T)]
  · linarith only [mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ X * R)]

private theorem Sf_bound (f : Sec5b.BinaryQuadForm) (hf : f.IsPrimitive)
    {m : ℕ} (hm : 1 ≤ m) (a n l : ℤ) (ha : Int.gcd a m = 1) :
    ‖Sec5b.Sf f m a n l‖ ≤ √2 / √(m : ℝ) := by
  have h := Sec5b.lemma5_5_bound f hf m hm a n l ha
  rwa [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, ← div_eq_mul_inv] at h

private theorem sum_modes {u m : ℕ} (hu : 1 ≤ u) (hm : 1 ≤ m)
    {C D T β : ℝ} (hc : 0 < C) (hT : 0 < T) {w : ℤ → ℝ}
    (hw : HasSum w (D * u)) (hle : ∀ n : ℤ, (1 + ((n : ℝ) / u) ^ 2)⁻¹ ≤ w n)
    {J S : ℤ × ℤ → ℂ} {d z : ℂ} (hd : ‖d‖ ≤ 1 / (u : ℝ) ^ 2)
    (hj : ∀ n l : ℤ, |β| * ‖J (n, l)‖ * T ≤
      C * ((1 + ((n : ℝ) / u) ^ 2)⁻¹ * (1 + ((l : ℝ) / u) ^ 2)⁻¹))
    (hs : ∀ n l : ℤ, ‖S (n, l)‖ ≤ √2 / √(m : ℝ))
    (h : HasSum (fun xy => d * J xy * S xy) z) :
    |β| * ‖z‖ ≤ (C * √2 * D ^ 2) / (√(m : ℝ) * T) := by
  have hw' : 0 ≤ w := fun n => (by positivity : 0 ≤ (1 + ((n : ℝ) / u) ^ 2)⁻¹).trans (hle n)
  have hh := (hw.mul hw (hw.summable.mul_of_nonneg hw.summable hw' hw')).mul_left
    (1 / (u : ℝ) ^ 2 * C * (√2 / √(m : ℝ)))
  have ht : ‖(|β| * T) • z‖ ≤ 1 / (u : ℝ) ^ 2 * C * (√2 / √(m : ℝ)) * (D * u * (D * u)) := by
    refine (h.const_smul (|β| * T)).norm_le_of_bounded hh ?_
    rintro ⟨n, l⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), norm_mul, norm_mul]
    have hj' := (hj n l).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (hle n) (hle l) (by positivity) (hw' n)) hc.le)
    calc
      _ = ‖d‖ * (|β| * ‖J (n, l)‖ * T) * ‖S (n, l)‖ := by ring
      _ ≤ 1 / (u : ℝ) ^ 2 * (C * (w n * w l)) * (√2 / √(m : ℝ)) :=
        mul_le_mul (mul_le_mul hd hj' (by positivity) (by positivity)) (hs n l)
          (norm_nonneg _) (mul_nonneg (by positivity) (mul_nonneg hc.le (mul_nonneg (hw' n) (hw' l))))
      _ = _ := by ring
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at ht
  apply le_of_mul_le_mul_right _ hT
  rw [mul_right_comm |β|]
  refine ht.trans_eq ?_
  field_simp

private theorem avg_norm {a b : ℂ} {B : ℝ} (ha : ‖a‖ ≤ B) (hb : ‖b‖ ≤ B) :
    ‖(1 / 2 : ℂ) * (a + b)‖ ≤ B := by
  rw [norm_mul, norm_div, norm_one, Complex.norm_ofNat]
  linarith [norm_add_le a b]

-- Keep the reduced denominator until summing over u. The two factors of u
-- from the block sums cancel the Poisson prefactor.
private theorem reduced_bound (Υ : Sec3.SmoothWeight) {K₁ : ℝ} (hK₁ : 0 < K₁) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (frakF : Sec5b.ShiftedQuadForm), frakF.IsValid →
        ∀ {X T : ℝ}, 0 < X → 0 < T →
          T / 100 < (frakF.shift : ℝ) →
          |(frakF.form.A : ℝ)| ≤ K₁ * T ∧ |(frakF.form.B : ℝ)| ≤ K₁ * T ∧
            |(frakF.form.C : ℝ)| ≤ K₁ * T →
          ∀ {u q : ℕ}, 1 ≤ u → 1 ≤ q → (q : ℝ) ≤ X →
            ∀ {r : ℕ}, Nat.Coprime r q →
              ∀ {β : ℝ}, |β| ≤ 1 / ((q : ℝ) * X * T) →
                |β| * ‖Rhat_fu frakF.form Υ X u ((r : ℝ) / (q : ℝ) + β)‖ ≤
                  C / (Real.sqrt (q0Val q u : ℝ) * T) := by
  obtain ⟨C, hC, h⟩ := bound_J_modes Υ hK₁
  obtain ⟨D, hD, h'⟩ := block_weight
  refine ⟨C * √2 * D ^ 2, by positivity, fun F hF X T hX hT ha hc u q hu hq hqX r hr β hβ => ?_⟩
  obtain ⟨w, hw, hw'⟩ := h' u hu
  obtain ⟨_, _, hm, hd, _, hcop, _⟩ := reducedParams_spec hq hu
  have hr' := (hr.of_dvd_right hd).mul_left hcop
  have hi : Int.gcd ((r : ℤ) * u0Val q u) (q0Val q u) = 1 := by
    simpa [Int.gcd_def, Int.natAbs_mul] using hr'.gcd_eq_one
  have hj := fun {a} hp he => @h F hF T X hT hX ha hc u q hu hq hqX β hβ a hp he
  have hs := fun n l => Sf_bound F.form hF.1 hm _ n l hi
  have H : ‖1 / (u : ℂ) ^ 2‖ ≤ 1 / (u : ℝ) ^ 2 := by simp
  rw [← Int.cast_natCast r]
  rcases Nat.even_or_odd u with he | ho
  · exact sum_modes hu hm hC hT hw hw' H (hj (by positivity : 0 < (u : ℝ)) (by linarith))
      hs (lemma_7_1_even F.form Υ hX hu he hq r β)
  rcases Nat.even_or_odd (q0Val q u) with he | he
  · exact sum_modes hu hm hC hT hw hw' H (hj (by positivity : 0 < (u : ℝ)) (by linarith))
      (fun n l => avg_norm (hs n l) (hs (n + ↑(q0Val q u / 2 : ℕ)) l))
      (lemma_7_1_odd_even F.form Υ hX ho hq he r β)
  · have h4 : Nat.Coprime (4 * r * u0Val q u) (q0Val q u) := by
      rw [mul_assoc]
      exact ((Nat.coprime_two_left.mpr he).pow_left 2).mul_left hr'
    have hi' : Int.gcd (4 * (r : ℤ) * u0Val q u) (q0Val q u) = 1 := by
      simpa [Int.gcd_def, Int.natAbs_mul] using h4.gcd_eq_one
    have he' : ‖1 / (2 * (u : ℂ) ^ 2)‖ ≤ 1 / (u : ℝ) ^ 2 := by
      simp only [norm_div, norm_one, norm_mul, Complex.norm_ofNat, norm_pow, Complex.norm_natCast]
      gcongr
      linarith [sq_nonneg (u : ℝ)]
    exact sum_modes hu hm hC hT hw hw' he' (hj (by positivity : 0 < 2 * (u : ℝ)) le_rfl)
      (fun n l => Sf_bound F.form hF.1 hm _ n (2 * l) hi')
      (lemma_7_1_odd_odd F.form Υ hX ho hq he r β)

end Modes

/-- Paper: §7, Proposition 7.2, eq. (7.6), p. 42 (non-division form, valid for all $|\beta| \le (qXT)^{-1}$
including $\beta = 0$, and for both even and odd $u$).
For any smooth weight $\Upsilon$ and coefficient-bound constant $K_1 > 0$, there exists
$C = C(\Upsilon, K_1) > 0$ such that for every valid shifted form $\mathfrak{f} = f - a$ with
$a > T / 100$ and $|A|, |B|, |C| \le K_1 T$, every $1 \le u$, $1 \le q \le X$, $\gcd(r, q) = 1$,
and $|\beta| \le (q X T)^{-1}$,
$$|\beta| \cdot \Big|\widehat{\mathcal{R}}_{f, u}\Big(\frac{r}{q} + \beta\Big)\Big|
\le C \frac{u}{\sqrt{q}\, T}.$$
Deviation: The implicit constant may also depend on the fixed smooth weight Υ (E-701; see
Printed.prop_7_2_false and Printed.eq_7_8_false in Sec7_Printed). Also clears `|β|` from the
denominator so the inequality holds at the arc center `β = 0` (omitted endpoint in division form
(7.6), p. 42), and notes that p. 42 miscites (3.4) instead of (3.3) for $a > T / 100$. -/
theorem prop_7_2_mul (Υ : Sec3.SmoothWeight) {K₁ : ℝ} (hK₁ : 0 < K₁) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (frakF : Sec5b.ShiftedQuadForm), frakF.IsValid →
        ∀ {X T : ℝ}, 0 < X → 0 < T →
          T / 100 < (frakF.shift : ℝ) →
          |(frakF.form.A : ℝ)| ≤ K₁ * T ∧ |(frakF.form.B : ℝ)| ≤ K₁ * T ∧
            |(frakF.form.C : ℝ)| ≤ K₁ * T →
          ∀ {u q : ℕ}, 1 ≤ u → 1 ≤ q → (q : ℝ) ≤ X →
            ∀ {r : ℕ}, Nat.Coprime r q →
              ∀ {β : ℝ}, |β| ≤ 1 / ((q : ℝ) * X * T) →
                |β| * ‖Rhat_fu frakF.form Υ X u ((r : ℝ) / (q : ℝ) + β)‖ ≤
                  C * (u : ℝ) / (Real.sqrt (q : ℝ) * T) := by
  obtain ⟨C, hC, h⟩ := reduced_bound Υ hK₁
  refine ⟨C, hC, fun F hF X T hX hT ha hc u q hu hq hqX r hr β hβ => ?_⟩
  refine (h F hF hX hT ha hc hu hq hqX hr hβ).trans ?_
  obtain ⟨_, _, hm, _, _, _, he, _⟩ := reducedParams_spec hq hu
  have hs := Real.sqrt_le_sqrt (show (q : ℝ) ≤ (q0Val q u : ℝ) * u ^ 2 by exact_mod_cast he)
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)] at hs
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hs (mul_pos hC hT).le]

/-- Paper: §7, Proposition 7.2, eq. (7.6), p. 42 (division form, valid for both even and odd $u$).
For $\beta \neq 0$ with $|\beta| \le (q X T)^{-1}$ and the same guarded hypotheses as
`prop_7_2_mul`,
$$\Big|\widehat{\mathcal{R}}_{f, u}\Big(\frac{r}{q} + \beta\Big)\Big|
\le C\, u\, (\sqrt{q}\, |\beta|\, T)^{-1}.$$
Deviation: The implicit constant may also depend on the fixed smooth weight Υ (E-701; see
Printed.prop_7_2_false and Printed.eq_7_8_false in Sec7_Printed). Also explicitly guards the
omitted endpoint `β ≠ 0` in the division form (7.6), p. 42. -/
theorem prop_7_2 (Υ : Sec3.SmoothWeight) {K₁ : ℝ} (hK₁ : 0 < K₁) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (frakF : Sec5b.ShiftedQuadForm), frakF.IsValid →
        ∀ {X T : ℝ}, 0 < X → 0 < T →
          T / 100 < (frakF.shift : ℝ) →
          |(frakF.form.A : ℝ)| ≤ K₁ * T ∧ |(frakF.form.B : ℝ)| ≤ K₁ * T ∧
            |(frakF.form.C : ℝ)| ≤ K₁ * T →
          ∀ {u q : ℕ}, 1 ≤ u → 1 ≤ q → (q : ℝ) ≤ X →
            ∀ {r : ℕ}, Nat.Coprime r q →
              ∀ {β : ℝ}, β ≠ 0 → |β| ≤ 1 / ((q : ℝ) * X * T) →
                ‖Rhat_fu frakF.form Υ X u ((r : ℝ) / (q : ℝ) + β)‖ ≤
                  C * (u : ℝ) * (Real.sqrt (q : ℝ) * |β| * T)⁻¹ := by
  obtain ⟨C, hC, h⟩ := prop_7_2_mul Υ hK₁
  refine ⟨C, hC, fun F hF X T hX hT ha hc u q hu hq hqX r hr β hβ hb => ?_⟩
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have ht := (le_div_iff₀ (by positivity : 0 < Real.sqrt (q : ℝ) * T)).mp
    (h F hF hX hT ha hc hu hq hqX hr hb)
  linarith only [ht]

/-! ### 4. Positive primitive null vectors, family bounds, and Theorem 7.3 (pp. 42–43) -/

/-- Paper: §1.1, eq. (1.2), p. 3; §2.2, eq. (2.16), p. 9 (settlement of `E-207`).
A primitive integer quadruple `v` on the positive Descartes cone:
$F(v) = 0$, $\gcd(v_0, v_1, v_2, v_3) = 1$, and $v_0 + v_1 + v_2 + v_3 > 0$.
Unlike `IsPrimitiveRootQuadruple`, this predicate is invariant under all coordinate swaps
`Sec3.swapCoord j` (needed to cover all four curvature slots for `E-207`). -/
@[expose] def IsPosPrimNull (v : Fin 4 → ℤ) : Prop :=
  descartesForm v = 0 ∧ IsPrimitiveQuadruple v ∧ 0 < v 0 + v 1 + v 2 + v 3

/-- Every coordinate swap `Sec3.swapCoord j v₀` of a primitive root quadruple `v₀` is a
positive primitive null vector (`E-207`). -/
theorem isPosPrimNull_swapCoord {v₀ : Fin 4 → ℤ} (hv₀ : IsPrimitiveRootQuadruple v₀)
    (j : Fin 4) :
    IsPosPrimNull (Sec3.swapCoord j v₀) := by
  refine ⟨(Sec3.descartesForm_swapCoord j v₀).trans hv₀.1, ?_, ?_⟩
  · intro d hd
    apply hv₀.2.1 d
    intro k
    simpa only [Sec3.swapCoord, Equiv.swap_apply_self] using hd (Equiv.swap j 3 k)
  · have h : (∑ i : Fin 4, Sec3.swapCoord j v₀ i) = ∑ i, v₀ i :=
      Equiv.sum_comp (Equiv.swap j 3) v₀
    rw [Fin.sum_univ_four, Fin.sum_univ_four] at h
    rw [h]
    exact hv₀.2.2.2.2.2.2.2

section

-- The cone and divisibility arguments of Sec3.swapped_valid use only these three hypotheses.
private theorem cone_preserved : ∀ {g : Matrix.GeneralLinearGroup (Fin 4) ℤ}, g ∈ apollonianGroup →
    ∀ u : Fin 4 → ℤ, descartesForm u = 0 → 0 < u 0 + u 1 + u 2 + u 3 →
    0 < (g.val.mulVec u) 0 + (g.val.mulVec u) 1 + (g.val.mulVec u) 2 + (g.val.mulVec u) 3 := by
  intro g hg
  have hrefl : ∀ s ∈ ({S1Unit, S2Unit, S3Unit, S4Unit} : Set (Matrix.GeneralLinearGroup (Fin 4) ℤ)),
      ∀ u : Fin 4 → ℤ, descartesForm u = 0 → 0 < u 0 + u 1 + u 2 + u 3 →
      0 < (s.val.mulVec u) 0 + (s.val.mulVec u) 1 + (s.val.mulVec u) 2 + (s.val.mulVec u) 3 := by
    intro s hs u hFu hsu
    simp only [descartesForm] at hFu
    rcases hs with rfl | rfl | rfl | rfl
    · simp only [S1Unit, S1, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      nlinarith [sq_nonneg (u 1 - u 2), sq_nonneg (u 2 - u 3), sq_nonneg (u 1 - u 3),
        sq_nonneg (u 1 + u 2 + u 3)]
    · simp only [S2Unit, S2, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      nlinarith [sq_nonneg (u 0 - u 2), sq_nonneg (u 2 - u 3), sq_nonneg (u 0 - u 3),
        sq_nonneg (u 0 + u 2 + u 3)]
    · simp only [S3Unit, S3, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      nlinarith [sq_nonneg (u 0 - u 1), sq_nonneg (u 1 - u 3), sq_nonneg (u 0 - u 3),
        sq_nonneg (u 0 + u 1 + u 3)]
    · simp only [S4Unit, S4, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      nlinarith [sq_nonneg (u 0 - u 1), sq_nonneg (u 1 - u 2), sq_nonneg (u 0 - u 2),
        sq_nonneg (u 0 + u 1 + u 2)]
  induction hg using Subgroup.closure_induction'' with
  | mem x hx => exact hrefl x hx
  | inv_mem x hx =>
    have hinv : x⁻¹ = x := by rcases hx with rfl | rfl | rfl | rfl <;> rfl
    rw [hinv]
    exact hrefl x hx
  | one => intro u _ hsu; simpa using hsu
  | mul x y hx hy ihx ihy =>
    intro u hFu hsu
    have hxy : (x * y).val.mulVec u = x.val.mulVec (y.val.mulVec u) := by
      rw [Units.val_mul, Matrix.mulVec_mulVec]
    rw [hxy]
    exact ihx _ (by rw [descartesForm_mulVec_of_mem_apollonianGroup hy, hFu]) (ihy u hFu hsu)

private theorem orbit_primitive {w : Fin 4 → ℤ} (hprimw : IsPrimitiveQuadruple w)
    (γ : Gamma) : IsPrimitiveQuadruple (vGamma w γ) := by
  intro d hd
  apply hprimw d
  intro i
  have hw' : w = (γ.val⁻¹).val.mulVec (γ.val.val.mulVec w) := by
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
  rw [hw']
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.dvd_sum fun k _ => Dvd.dvd.mul_left (hd k) _

private theorem cone_A_pos {a b c d B : ℤ} (ha : 0 < a) (hs : 0 < a + b + c + d)
    (hF : 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) - (a + b + c + d) ^ 2 = 0)
    (hdet : (a + b) * (a + d) - B ^ 2 = a ^ 2) : 0 < a + b := by
  by_contra hAn
  push Not at hAn
  have hAC : 0 < (a + b) * (a + d) := by nlinarith [sq_nonneg B]
  have hAn' : a + b < 0 := by
    rcases hAn.lt_or_eq with h | h
    · exact h
    · rw [h, zero_mul] at hAC; exact absurd hAC (lt_irrefl 0)
  have hCn : a + d < 0 := by
    by_contra hC; push Not at hC; nlinarith
  nlinarith [sq_nonneg (a - c), sq_nonneg (a + c)]

end

/-- Paper: §2.2, eq. (2.16), p. 9; §5.2, p. 29.
Generalization of `Sec5b.ShiftedQuadForm.ofGamma_isValid` to any positive primitive null vector
`v` (in particular every `Sec3.swapCoord j v₀`): whenever $a_\gamma > 0$, the shifted binary
quadratic form $\mathfrak{f}_\gamma$ is valid. -/
theorem ofGamma_isValid_of_posPrimNull {v : Fin 4 → ℤ} (hv : IsPosPrimNull v)
    (γ : Gamma) (ha : 0 < aGamma v γ) :
    (Sec5b.ShiftedQuadForm.ofGamma v γ).IsValid := by
  obtain ⟨hFw, hprimw, hsw⟩ := hv
  have hγ : γ.val ∈ apollonianGroup := (mem_Gamma_iff.mp γ.property).1
  have hF : descartesForm (vGamma v γ) = 0 := by
    rw [vGamma, descartesForm_mulVec_of_mem_apollonianGroup hγ, hFw]
  have hs : 0 < vGamma v γ 0 + vGamma v γ 1 + vGamma v γ 2 + vGamma v γ 3 :=
    cone_preserved hγ v hFw hsw
  have hprim := orbit_primitive hprimw γ
  have hdisc := discriminant_fGamma hFw γ
  have hB := two_mul_BGamma hFw γ
  have hdet : AGamma v γ * CGamma v γ - BGamma v γ ^ 2 = aGamma v γ ^ 2 := by linarith
  simp only [descartesForm] at hF
  unfold AGamma CGamma aGamma bGamma cGamma dGamma at *
  set a := vGamma v γ 0
  set b := vGamma v γ 1
  set c := vGamma v γ 2
  set d := vGamma v γ 3
  set B := BGamma v γ
  refine ⟨?_, ?_, ha, ?_⟩
  · rw [Sec5b.BinaryQuadForm.isPrimitive_iff_dvd]
    intro g hA hB' hC
    replace hA : (g : ℤ) ∣ a + b := hA
    replace hB' : (g : ℤ) ∣ B := hB'
    replace hC : (g : ℤ) ∣ a + d := hC
    have hg2 : (g : ℤ) ^ 2 ∣ a ^ 2 := by
      rw [← hdet, sq (g : ℤ)]
      exact dvd_sub (mul_dvd_mul hA hC) (sq B ▸ mul_dvd_mul hB' hB')
    have hga : (g : ℤ) ∣ a := (Int.pow_dvd_pow_iff two_ne_zero).mp hg2
    have hgb : (g : ℤ) ∣ b := by simpa using dvd_sub hA hga
    have hgd : (g : ℤ) ∣ d := by simpa using dvd_sub hC hga
    have hgc : (g : ℤ) ∣ c := by
      have h1 : c = a + b + d - 2 * B := by linarith
      rw [h1]
      exact dvd_sub (dvd_add (dvd_add hga hgb) hgd) (Dvd.dvd.mul_left hB' 2)
    apply hprim g
    intro i
    fin_cases i
    · exact hga
    · exact hgb
    · exact hgc
    · exact hgd
  · exact cone_A_pos ha hs hF hdet
  · exact hdet

section

private theorem matrix_entry_le (A : Matrix (Fin 4) (Fin 4) ℤ) (i j : Fin 4) :
    |(A i j : ℝ)| ≤ frobNormInt A := by
  apply Real.abs_le_sqrt
  simp only [frobNormSq, Matrix.map_apply]
  refine le_trans (Finset.single_le_sum (f := fun k => (A i k : ℝ) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)) ?_
  exact Finset.single_le_sum (f := fun l => ∑ k, (A l k : ℝ) ^ 2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)

private theorem matrix_action_le (A : Matrix (Fin 4) (Fin 4) ℤ) (v : Fin 4 → ℤ)
    {R V : ℝ} (hr : frobNormInt A < R) (hv : ∀ j, |(v j : ℝ)| ≤ V) (i : Fin 4) :
    |(A.mulVec v i : ℝ)| ≤ 4 * R * V := by
  have hR := (frobNorm_nonneg _).trans hr.le
  simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin 4, R * V := Finset.sum_le_sum fun j _ => by
      rw [abs_mul]
      exact mul_le_mul ((matrix_entry_le A i j).trans hr.le) (hv j) (abs_nonneg _) hR
    _ = _ := by simp [mul_assoc]

private theorem coeff_le (v : Fin 4 → ℤ) (γ : Gamma) {R : ℝ}
    (h : ∀ i, |(vGamma v γ i : ℝ)| ≤ R) :
    |(AGamma v γ : ℝ)| ≤ 4 * R ∧ |(BGamma v γ : ℝ)| ≤ 4 * R ∧ |(CGamma v γ : ℝ)| ≤ 4 * R := by
  have hdiv (z : ℤ) : |((z / 2 : ℤ) : ℝ)| ≤ |(z : ℝ)| := by
    exact_mod_cast Int.abs_ediv_le_abs z 2
  simp only [AGamma, BGamma, CGamma, aGamma, bGamma, cGamma, dGamma]
  refine ⟨?_, (hdiv _).trans ?_, ?_⟩ <;>
    simp only [Int.cast_add, Int.cast_sub, abs_le] <;>
    constructor <;> linarith [(abs_le.mp (h 0)).1, (abs_le.mp (h 0)).2,
      (abs_le.mp (h 1)).1, (abs_le.mp (h 1)).2, (abs_le.mp (h 2)).1, (abs_le.mp (h 2)).2,
      (abs_le.mp (h 3)).1, (abs_le.mp (h 3)).2]

end

/-- Paper: §3.1, eq. (3.3), p. 12; §7, p. 42 ($|\nabla f| \ll T X$).
Uniform linear-in-$T$ bound on the coefficients $(A, B, C)$ of every form in `Sec3.familyPairs v P N`
(from $\|\gamma_1\| < 2 T_1$, $\|\gamma_2\| < 2 T_2$, $T_1 T_2 = T$). -/
theorem familyPairs_coeff_bound (v : Fin 4 → ℤ) (P : Sec3.CircleParams) :
    ∃ K₁ : ℝ, 0 < K₁ ∧ ∀ (N : ℕ), 1 ≤ N → ∀ p ∈ Sec3.familyPairs v P N,
      let f := (Sec5b.tag v p).form
      |(f.A : ℝ)| ≤ K₁ * Sec3.paramT N ∧
      |(f.B : ℝ)| ≤ K₁ * Sec3.paramT N ∧
      |(f.C : ℝ)| ≤ K₁ * Sec3.paramT N := by
  let V := 1 + ∑ i, |(v i : ℝ)|
  have hV : 0 < V := by dsimp only [V]; positivity
  have hv (i : Fin 4) : |(v i : ℝ)| ≤ V :=
    (Finset.single_le_sum (f := fun j => |(v j : ℝ)|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)).trans (le_add_of_nonneg_left one_pos.le)
  refine ⟨256 * V, by positivity, fun N _ p hp => ?_⟩
  obtain ⟨_, h₁, h₂, _⟩ := Sec3.mem_familyPairs.mp hp
  have h (i : Fin 4) : |(vGamma v (p.1 * p.2) i : ℝ)| ≤ 64 * V * Sec3.paramT N := by
    rw [vGamma, Subgroup.coe_mul, Units.val_mul, ← Matrix.mulVec_mulVec]
    refine (matrix_action_le _ _ h₁.2 (matrix_action_le _ v h₂.2 hv) i).trans_eq ?_
    rw [← P.T₁_mul_T₂ (Nat.cast_nonneg N), Sec3.CircleParams.T₂]
    ring
  have hc := coeff_le v (p.1 * p.2) h
  rw [show 4 * (64 * V * Sec3.paramT N) = 256 * V * Sec3.paramT N by ring] at hc
  exact hc

section

private theorem family_gcd_bound {v : Fin 4 → ℤ} (hv : IsPosPrimNull v) (P : Sec3.CircleParams)
    (Υ : Sec3.SmoothWeight) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 1 ≤ N → ∀ p ∈ Sec3.familyPairs v P N,
      ∀ {u q : ℕ}, 1 ≤ u → 1 ≤ q → (q : ℝ) ≤ Sec3.paramX N →
        ∀ {r : ℕ}, Nat.Coprime r q →
          ∀ {β : ℝ}, |β| ≤ 1 / ((q : ℝ) * Sec3.paramM N) →
            |β| * ‖Rhat_fu (Sec5b.tag v p).form Υ (Sec3.paramX N) u ((r : ℝ) / (q : ℝ) + β)‖ ≤
              C * (Nat.gcd u q : ℝ) / (Real.sqrt (q : ℝ) * Sec3.paramT N) := by
  obtain ⟨K, hK, hk⟩ := familyPairs_coeff_bound v P
  obtain ⟨C, hC, h⟩ := reduced_bound Υ hK
  refine ⟨C, hC, fun N hN p hp u q hu hq hqX r hr β hβ => ?_⟩
  have hn : 0 < (N : ℝ) := by positivity
  have hT : 0 < Sec3.paramT N := Real.rpow_pos_of_pos hn _
  have hX : 0 < Sec3.paramX N := Real.rpow_pos_of_pos hn _
  have ha : Sec3.paramT N / 100 < ((Sec5b.tag v p).shift : ℝ) := by
    rw [← P.T₁_mul_T₂ hn.le]
    exact (Sec3.mem_familyPairs.mp hp).2.2.2
  have hf : (Sec5b.tag v p).IsValid := ofGamma_isValid_of_posPrimNull hv (p.1 * p.2)
    (by exact_mod_cast (show 0 < ((Sec5b.tag v p).shift : ℝ) by linarith))
  rw [Sec3.paramM, ← mul_assoc] at hβ
  refine (h _ hf hX hT ha (hk N hN p hp) hu hq hqX hr hβ).trans ?_
  have hm := (reducedParams_spec hq hu).2.2.1
  have hh : qtildeVal q u ≤ Nat.gcd u q ^ 2 :=
    Nat.le_of_dvd (pow_pos (Nat.gcd_pos_of_pos_left _ hu) 2) gcd_pow_left_dvd_pow_gcd
  have he : q ≤ q0Val q u * Nat.gcd u q ^ 2 :=
    (Nat.div_mul_cancel (Nat.gcd_dvd_right (u ^ 2) q)).symm.le.trans (Nat.mul_le_mul_left _ hh)
  have hs := Real.sqrt_le_sqrt (show (q : ℝ) ≤ (q0Val q u : ℝ) * (Nat.gcd u q : ℝ) ^ 2 by
    exact_mod_cast he)
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)] at hs
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hs (mul_pos hC hT).le]

end

/-- Paper: §7, Proposition 7.2, eq. (7.6), p. 42 (specialized to `Sec3.familyPairs v P N`).
Non-division form of Proposition 7.2 for every pair $p \in \mathfrak{F}_T$, every $1 \le u$,
$1 \le q \le X$, $\gcd(r, q) = 1$, and $|\beta| \le (q M)^{-1}$.
Deviation: The implicit constant may also depend on the fixed smooth weight Υ (E-701; see
Printed.prop_7_2_false and Printed.eq_7_8_false in Sec7_Printed). -/
theorem prop_7_2_family {v : Fin 4 → ℤ} (hv : IsPosPrimNull v) (P : Sec3.CircleParams)
    (Υ : Sec3.SmoothWeight) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 1 ≤ N → ∀ p ∈ Sec3.familyPairs v P N,
      ∀ {u q : ℕ}, 1 ≤ u → 1 ≤ q → (q : ℝ) ≤ Sec3.paramX N →
        ∀ {r : ℕ}, Nat.Coprime r q →
          ∀ {β : ℝ}, |β| ≤ 1 / ((q : ℝ) * Sec3.paramM N) →
            |β| * ‖Rhat_fu (Sec5b.tag v p).form Υ (Sec3.paramX N) u ((r : ℝ) / (q : ℝ) + β)‖ ≤
              C * (u : ℝ) / (Real.sqrt (q : ℝ) * Sec3.paramT N) := by
  obtain ⟨C, hC, h⟩ := family_gcd_bound hv P Υ
  refine ⟨C, hC, fun N hN p hp u q hu hq hqX r hr β hβ => ?_⟩
  refine (h N hN p hp hu hq hqX hr hβ).trans ?_
  have ht : 0 < Sec3.paramT N := Real.rpow_pos_of_pos (by positivity) _
  gcongr
  exact Nat.le_of_dvd hu (Nat.gcd_dvd_left u q)

section Family
open Sec3

private theorem moebius_norm (u : ℕ) : ‖(ArithmeticFunction.moebius u : ℂ)‖ ≤ 1 := by
  by_cases hsf : Squarefree u
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]
    simp
  · have h0 : ArithmeticFunction.moebius u = 0 := by simp [ArithmeticFunction.moebius, hsf]
    simp [h0]

private theorem ceil_sub_bound {x : ℝ} (h : 0 < x) : ((⌈x⌉₊ - 1 : ℕ) : ℝ) ≤ x :=
  (Nat.lt_ceil.mp (Nat.sub_lt (Nat.ceil_pos.mpr h) one_pos)).le

private theorem U_pos (P : CircleParams) {N : ℕ} (hN : 1 ≤ N) : 0 < P.U N := by
  simp only [CircleParams.U, CircleParams.Q₀, paramT]
  positivity

private theorem gcd_sum_trivial {U : ℝ} (hU : 0 < U) (q : ℕ) :
    ∑ u ∈ Finset.Ico 1 ⌈U⌉₊, (Nat.gcd u q : ℝ) ≤ U ^ 2 := by
  calc
    _ ≤ ∑ _ ∈ Finset.Ico 1 ⌈U⌉₊, U := by
      refine Finset.sum_le_sum fun i hi => ?_
      obtain ⟨hi, h⟩ := Finset.mem_Ico.mp hi
      exact (Nat.cast_le.mpr (Nat.le_of_dvd hi (Nat.gcd_dvd_left i q))).trans (Nat.lt_ceil.mp h).le
    _ ≤ _ := by
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, sq]
      exact mul_le_mul_of_nonneg_right (ceil_sub_bound hU) hU.le

private theorem weighted_pairs {ι : Type} (s : Finset ι) {F : ι → ℂ}
    {z : ι → ℂ} (hz : ∀ i, ‖z i‖ = 1) {b c : ℝ} (hb : 0 ≤ b)
    (h : ∀ i ∈ s, b * ‖F i‖ ≤ c) {m : ℂ} (hm : ‖m‖ ≤ 1) :
    b * ‖m * ∑ i ∈ s, z i * F i‖ ≤ s.card * c := by
  rw [norm_mul]
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (norm_nonneg _) hm) hb) ?_
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hb).trans ?_
  rw [Finset.mul_sum, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [norm_mul, hz, one_mul]
  exact h i hi

private theorem RNU_gcd_bound {v : Fin 4 → ℤ} (hv : IsPosPrimNull v) (P : CircleParams)
    (Υ : SmoothWeight) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 1 ≤ N →
      ∀ {q : ℕ}, 1 ≤ q → (q : ℝ) ≤ paramX N →
        ∀ {r : ℕ}, Nat.Coprime r q →
          ∀ {β : ℝ}, |β| ≤ 1 / ((q : ℝ) * paramM N) →
            |β| * ‖RNU_hat v Υ P N ((r : ℝ) / (q : ℝ) + β)‖ ≤
              C * (∑ u ∈ Finset.Ico 1 ⌈P.U N⌉₊, (Nat.gcd u q : ℝ)) *
                paramT N ^ (delta - 1) / Real.sqrt (q : ℝ) := by
  obtain ⟨A, hA, h⟩ := family_gcd_bound hv P Υ
  obtain ⟨B, hB, hcard⟩ := card_familyPairs_le v P
  refine ⟨A * B, by positivity, fun N hN q hq hx r hr β hβ => ?_⟩
  have hT : 0 < paramT N := Real.rpow_pos_of_pos (by positivity) _
  rw [eq_7_1 v Υ P (by positivity)]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (abs_nonneg _)).trans ?_
  rw [Finset.mul_sum]
  conv_rhs => simp only [Finset.mul_sum, Finset.sum_mul, Finset.sum_div, Real.rpow_sub_one hT.ne']
  refine Finset.sum_le_sum fun u hu => ?_
  have hu' := (Finset.mem_Ico.mp hu).1
  refine (weighted_pairs (familyPairs v P N) (F := fun p =>
    Rhat_fu (Sec5b.tag v p).form Υ (paramX N) u ((r : ℝ) / q + β))
    (z := fun p => eChar (-((Sec5b.tag v p).shift : ℝ) * ((r : ℝ) / q + β)))
    (fun _ => char_norm _) (abs_nonneg β)
    (fun p hp => h N hN p hp hu' hq hx hr hβ) (moebius_norm u)).trans ?_
  refine (mul_le_mul_of_nonneg_right (hcard N hN) (by positivity)).trans_eq ?_
  ring

end Family

/-- Paper: §7, Proof of Theorem 7.3, p. 42 (bottom display; fixed-weight helper version).
Summing Proposition 7.2 over $1 \le u < U$ and $\mathfrak{f} \in \mathfrak{F}_T$ (using
$\#\mathfrak{F}_T \ll T^\delta$, eq. (3.4)) gives
$$|\beta| \cdot \Big|\widehat{\mathcal{R}_N^U}\Big(\frac{r}{q} + \beta\Big)\Big|
\le C\, U^2 T^{\delta - 1} q^{-1/2}$$
for all $N \ge 1$, $1 \le q \le X$, $\gcd(r, q) = 1$, and $|\beta| \le (q M)^{-1}$, with a
constant depending on `Υ`. See `norm_RNU_hat_minor_I_uniform` for the §1.4 weight-independent
version on the printed range $q < Q_0$. -/
theorem norm_RNU_hat_minor_I {v : Fin 4 → ℤ} (hv : IsPosPrimNull v) (P : Sec3.CircleParams)
    (Υ : Sec3.SmoothWeight) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 1 ≤ N →
      ∀ {q : ℕ}, 1 ≤ q → (q : ℝ) ≤ Sec3.paramX N →
        ∀ {r : ℕ}, Nat.Coprime r q →
          ∀ {β : ℝ}, |β| ≤ 1 / ((q : ℝ) * Sec3.paramM N) →
            |β| * ‖Sec3.RNU_hat v Υ P N ((r : ℝ) / (q : ℝ) + β)‖ ≤
              C * P.U N ^ 2 * Sec3.paramT N ^ (Sec3.delta - 1) / Real.sqrt (q : ℝ) := by
  obtain ⟨C, hC, h⟩ := RNU_gcd_bound hv P Υ
  refine ⟨C, hC, fun N hN q hq hx r hr β hβ => ?_⟩
  have ht : 0 < Sec3.paramT N := Real.rpow_pos_of_pos (by positivity) _
  refine (h N hN hq hx hr hβ).trans ?_
  gcongr
  exact gcd_sum_trivial (U_pos P hN) q

section Uniform
open Sec3 Filter

-- Overcount the gcd by the sum of the common divisors. For each divisor d of q,
-- there are at most U / d positive multiples below U.
private theorem gcd_sum_bound {U : ℝ} (hU : 0 < U) {q : ℕ} (hq : 1 ≤ q) :
    ∑ u ∈ Finset.Ico 1 ⌈U⌉₊, (Nat.gcd u q : ℝ) ≤ (q.divisors.card : ℝ) * U := by
  calc
    _ ≤ ∑ u ∈ Finset.Ico 1 ⌈U⌉₊, ∑ d ∈ q.divisors, if d ∣ u then (d : ℝ) else 0 := by
      refine Finset.sum_le_sum fun u _ => ?_
      rw [← Finset.sum_filter]
      exact Finset.single_le_sum (f := Nat.cast) (fun _ _ => Nat.cast_nonneg _)
        (Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, by omega⟩,
          Nat.gcd_dvd_left _ _⟩)
    _ ≤ _ := by
      rw [Finset.sum_comm, ← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun d _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      refine le_trans ?_ (ceil_sub_bound hU)
      have hh : ((Finset.Ico 1 ⌈U⌉₊).filter (fun k => d ∣ k)).card ≤ (⌈U⌉₊ - 1) / d := by
        rw [← Nat.card_multiples']
        apply Finset.card_le_card
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hi ⊢
        exact ⟨by omega, by omega, hi.2⟩
      exact_mod_cast (Nat.mul_le_mul_right d hh).trans (Nat.div_mul_le_self _ _)

private theorem Q_power (P : CircleParams) {N : ℝ} (hN : 0 ≤ N) :
    P.Q₀ N = N ^ ((delta - P.Θ₁) / 2000) := by
  rw [CircleParams.Q₀, paramT, ← Real.rpow_mul hN]
  congr 1
  ring

private theorem Q_range (P : CircleParams) {N : ℕ} (hN : 1 ≤ N) :
    1 ≤ P.Q₀ N ∧ P.Q₀ N ≤ paramX N ∧ P.Q₀ N * P.K₀ N ≤ paramX N := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have he := P.Θ₁_lt_delta
  have ha := P.one_lt_Θ₁
  rw [CircleParams.K₀, Q_power P (Nat.cast_nonneg N), paramX, ← pow_succ']
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg N)]
  refine ⟨Real.one_le_rpow hn (by linarith), Real.rpow_le_rpow_of_exponent_le hn ?_,
    Real.rpow_le_rpow_of_exponent_le hn ?_⟩ <;> norm_num <;> linarith [delta_lt_two]

private theorem absorb_divisors (P : CircleParams) {C : ℝ} (hC : 0 < C) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ q : ℕ, (q : ℝ) < P.Q₀ N → C * q.divisors.card ≤ P.U N := by
  let ε := P.η₀ ^ 2 / 200
  have hε : 0 < ε := by have := P.η₀_pos; dsimp [ε]; positivity
  let D := PaperLib.Nat.divisorRpowBoundConst ε
  have hd : 0 < D := PaperLib.Nat.divisorRpowBoundConst_pos hε
  have ha : 0 < (delta - P.Θ₁) / 2000 := by linarith [P.Θ₁_lt_delta]
  have hg : Tendsto (fun n : ℕ => P.Q₀ n ^ ε) atTop atTop := by
    apply (tendsto_rpow_atTop hε).comp
    simp_rw [fun n : ℕ => Q_power P (Nat.cast_nonneg n)]
    exact (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  obtain ⟨n, hn⟩ := eventually_atTop.1 (hg.eventually (eventually_ge_atTop (C * D)))
  refine ⟨max 1 n, le_max_left _ _, fun N hN q hq => ?_⟩
  have hQ : 0 < P.Q₀ N := (Nat.cast_nonneg _).trans_lt hq
  have ht := PaperLib.Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow hε q
  calc
    _ ≤ C * (D * (q : ℝ) ^ ε) := mul_le_mul_of_nonneg_left ht hC.le
    _ = C * D * (q : ℝ) ^ ε := (mul_assoc _ _ _).symm
    _ ≤ P.Q₀ N ^ ε * P.Q₀ N ^ ε :=
      mul_le_mul (hn _ ((le_max_right _ _).trans hN))
        (Real.rpow_le_rpow (by positivity) hq.le hε.le) (by positivity) (by positivity)
    _ = P.U N := by
      rw [← Real.rpow_add hQ, CircleParams.U, show ε + ε = P.η₀ ^ 2 / 100 by dsimp [ε]; ring]

end Uniform

/-- Paper: §7, Proof of Theorem 7.3, p. 42 (bottom display; §1.4 uniform-in-`Υ` constant).
On the printed §7 range $1 \le q < Q_0$, $r < q$, $\gcd(r, q) = 1$, and $|\beta| < 1 / (q M)$,
retaining $q_0^{-1/2}$ from Lemma 5.5 yields $\sum_{u < U} \sqrt{(q, u^2)} \le U \tau(q) \ll U^{3/2}$,
whose spare $U^{1/2}$ factor absorbs the $\Upsilon$-dependent pointwise constant for large $N$,
restoring the §1.4 weight-independent constant $C$ (`∃ C` before `∀ Υ`). -/
theorem norm_RNU_hat_minor_I_uniform {v : Fin 4 → ℤ} (hv : IsPosPrimNull v)
    (P : Sec3.CircleParams) :
    ∃ C : ℝ, 0 < C ∧ ∀ Υ : Sec3.SmoothWeight, ∃ N₀ : ℕ, 1 ≤ N₀ ∧
    ∀ N : ℕ, N₀ ≤ N → ∀ q r : ℕ, 1 ≤ q → (q : ℝ) < P.Q₀ N →
      r < q → Nat.Coprime r q →
    ∀ β : ℝ, |β| < 1 / ((q : ℝ) * Sec3.paramM N) →
      |β| * ‖Sec3.RNU_hat v Υ P N ((r : ℝ) / q + β)‖ ≤
        C * P.U N ^ 2 * Sec3.paramT N ^ (Sec3.delta - 1) / Real.sqrt (q : ℝ) := by
  refine ⟨1, one_pos, fun Υ => ?_⟩
  obtain ⟨C, hC, h⟩ := RNU_gcd_bound hv P Υ
  obtain ⟨N₀, hn, h'⟩ := absorb_divisors P hC
  refine ⟨N₀, hn, fun N hN q r hq hq' _ hr β hβ => ?_⟩
  have hn' := hn.trans hN
  have ht : 0 < Sec3.paramT N := Real.rpow_pos_of_pos (by positivity) _
  have hu := U_pos P hn'
  refine (h N hn' hq (hq'.le.trans (Q_range P hn').2.1) hr hβ.le).trans ?_
  rw [one_mul]
  gcongr
  calc
    _ ≤ C * ((q.divisors.card : ℝ) * P.U N) :=
      mul_le_mul_of_nonneg_left (gcd_sum_bound hu hq) hC.le
    _ ≤ _ := by
      rw [← mul_assoc, sq]
      exact mul_le_mul_of_nonneg_right (h' N hN q hq') hu.le

section Arcs
open Sec3 MeasureTheory
open scoped Real

-- Use a common majorant on the two arcs. The two bounds on w separately control
-- the constant and quadratic terms after multiplying by 1 + (b x)².
private theorem arc_integral {b A : ℝ} (hb : 0 < b) {s : Set ℝ} (hs : MeasurableSet s)
    {w : ℝ → ℝ} (hw : ∀ x ∈ s, 0 ≤ w x ∧ w x ≤ 1 ∧ w x ≤ |b * x|)
    (F : ℝ → ℂ) (h : ∀ x ∈ s, |x| * ‖F x‖ ≤ A) :
    ∫ x in s, w x ^ 2 * ‖F x‖ ^ 2 ≤ 2 * π * b * A ^ 2 := by
  let g := fun x : ℝ => 2 * (b * A) ^ 2 * (1 + (b * x) ^ 2)⁻¹
  have hi : Integrable g := (integrable_inv_one_add_mul_sq hb.ne').const_mul _
  have hpt : ∀ x ∈ s, w x ^ 2 * ‖F x‖ ^ 2 ≤ g x := by
    intro x hx
    obtain ⟨hw0, hw1, hw2⟩ := hw x hx
    have ha := mul_le_mul_of_nonneg_left (h x hx) hb.le
    have h1 : w x * ‖F x‖ ≤ b * A := by
      rw [abs_mul, abs_of_pos hb] at hw2
      exact (mul_le_mul_of_nonneg_right hw2 (norm_nonneg _)).trans (by rwa [mul_assoc])
    have h2 : w x * ‖F x‖ * |b * x| ≤ b * A := by
      rw [abs_mul, abs_of_pos hb]
      refine (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) hw1)
        (by positivity : 0 ≤ b * |x|)).trans ?_
      linarith only [ha]
    have h3 := pow_le_pow_left₀ (mul_nonneg hw0 (norm_nonneg _)) h1 2
    have h4 := pow_le_pow_left₀ (mul_nonneg (mul_nonneg hw0 (norm_nonneg _)) (abs_nonneg _)) h2 2
    rw [mul_pow, sq_abs] at h4
    dsimp only [g]
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), ← mul_pow, mul_add, mul_one]
    linarith only [h3, h4]
  have he : ∫ x, g x = 2 * π * b * A ^ 2 := by
    dsimp only [g]
    rw [integral_const_mul, integral_univ_inv_one_add_mul_sq, abs_of_pos hb]
    field_simp
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => ?_) hi.integrableOn
    ((ae_restrict_mem hs).mono hpt)).trans ?_
  · exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
  · exact (setIntegral_le_integral hi (Filter.Eventually.of_forall fun x =>
      mul_nonneg (by positivity) (by positivity))).trans_eq he

private theorem sum_reduced {Q A : ℝ} (hQ : 0 < Q) (ha : 0 ≤ A)
    (I : ℕ → ℕ → ℝ)
    (h : ∀ q r : ℕ, 1 ≤ q → (q : ℝ) < Q → r < q → Nat.Coprime r q → I q r ≤ A / q) :
    (∑ q ∈ Finset.Ico 1 ⌈Q⌉₊, ∑ r ∈ Finset.range q with Nat.Coprime r q, I q r) ≤ Q * A := by
  refine le_trans (b := ∑ _ ∈ Finset.Ico 1 ⌈Q⌉₊, A) (Finset.sum_le_sum fun q hq => ?_) ?_
  · obtain ⟨hq, hq'⟩ := Finset.mem_Ico.mp hq
    let s := (Finset.range q).filter (fun r => Nat.Coprime r q)
    have hc : (s.card : ℝ) ≤ q := by
      apply Nat.cast_le.mpr
      exact (Finset.card_filter_le _ _).trans_eq
        (Finset.card_range q)
    calc
      _ ≤ ∑ _ ∈ s, A / q := Finset.sum_le_sum fun r hr =>
        h q r hq (Nat.lt_ceil.mp hq') (Finset.mem_range.mp (Finset.mem_filter.mp hr).1)
          (Finset.mem_filter.mp hr).2
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ A / q)).trans_eq
          (mul_div_cancel₀ _ (by positivity : (q : ℝ) ≠ 0))
  · rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (ceil_sub_bound hQ) ha

private theorem arc_width (P : CircleParams) {N q : ℕ} (hn : 1 ≤ N) (hq : 1 ≤ q)
    (hq' : (q : ℝ) < P.Q₀ N) :
    P.K₀ N / N ≤ 1 / (q * paramM N) := by
  have ht : 0 < paramT N := Real.rpow_pos_of_pos (by positivity) _
  have hx : 0 < paramX N := Real.rpow_pos_of_pos (by positivity) _
  have hk : 0 ≤ P.K₀ N := sq_nonneg _
  have he := (mul_le_mul_of_nonneg_right hq'.le hk).trans (Q_range P hn).2.2
  rw [paramM, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right he (mul_pos hx ht).le, paramT_mul_paramX_sq (Nat.cast_nonneg N)]

private theorem power_saving (P : CircleParams) :
    ∃ η : ℝ, 0 < η ∧ ∀ N : ℕ, 1 ≤ N →
      P.Q₀ N * P.U N ^ 4 / P.K₀ N = (N : ℝ) ^ (-η) := by
  let a := (delta - P.Θ₁) / 2000
  have ha : 0 < a := by dsimp [a]; linarith [P.Θ₁_lt_delta]
  refine ⟨a * (1 - P.η₀ ^ 2 / 25), mul_pos ha (by nlinarith [P.η₀_pos, P.η₀_lt_one]), fun N hn => ?_⟩
  have hn' : 0 < (N : ℝ) := by positivity
  rw [CircleParams.U, CircleParams.K₀, Q_power P hn'.le]
  simp only [← Real.rpow_mul hn'.le,
    ← Real.rpow_mul_natCast hn'.le, ← Real.rpow_add hn', ← Real.rpow_sub hn']
  congr 1
  dsimp [a]
  ring

private theorem assemble_saving (P : CircleParams) {C η : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (he : P.Q₀ N * P.U N ^ 4 / P.K₀ N = (N : ℝ) ^ (-η)) :
    P.Q₀ N * (2 * π * ((N : ℝ) / P.K₀ N) * (C * P.U N ^ 2 * paramT N ^ (delta - 1)) ^ 2) =
      (2 * π * C ^ 2) * (N : ℝ) * paramT N ^ (2 * (delta - 1)) * (N : ℝ) ^ (-η) := by
  have ht : 0 < paramT N := Real.rpow_pos_of_pos (by positivity) _
  rw [← he, mul_comm 2 (delta - 1), Real.rpow_mul ht.le, Real.rpow_two]
  ring

private theorem minor_arc_estimate {v : Fin 4 → ℤ} (hv : IsPosPrimNull v) (P : CircleParams)
    (s : ℕ → ℕ → Set ℝ) (w : ℕ → ℝ → ℝ)
    (hs : ∀ N q : ℕ, MeasurableSet (s N q))
    (hw : ∀ N q : ℕ, 1 ≤ N → 1 ≤ q → (q : ℝ) < P.Q₀ N → ∀ x ∈ s N q,
      |x| < 1 / (q * paramM N) ∧ 0 ≤ w N x ∧ w N x ≤ 1 ∧ w N x ≤ |((N : ℝ) / P.K₀ N) * x|) :
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧
      ∀ Υ : SmoothWeight, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        (∑ q ∈ Finset.Ico 1 ⌈P.Q₀ N⌉₊, ∑ r ∈ Finset.range q with Nat.Coprime r q,
          ∫ β in s N q, w N β ^ 2 * ‖RNU_hat v Υ P N ((r : ℝ) / q + β)‖ ^ 2) ≤
          C * (N : ℝ) * paramT N ^ (2 * (delta - 1)) * (N : ℝ) ^ (-η) := by
  obtain ⟨C, hC, h⟩ := norm_RNU_hat_minor_I_uniform hv P
  obtain ⟨η, hη, he⟩ := power_saving P
  refine ⟨η, 2 * π * C ^ 2, hη, by positivity, fun Υ => ?_⟩
  obtain ⟨n, hn, hh⟩ := h Υ
  refine ⟨n, hn, fun N hN => ?_⟩
  have hn' := hn.trans hN
  have hQ := one_pos.trans_le (Q_range P hn').1
  have hk : 0 < P.K₀ N := sq_pos_of_pos hQ
  rw [← assemble_saving P hn' (he N hn')]
  refine sum_reduced hQ (by positivity) _ fun q r hq hq' hr hr' => ?_
  have hx := hw N q hn' hq hq'
  refine (arc_integral (by positivity : 0 < (N : ℝ) / P.K₀ N)
    (hs N q) (w := w N) (fun x hxs => (hx x hxs).2)
    (fun x => RNU_hat v Υ P N ((r : ℝ) / q + x))
    (fun x hxs => hh N hN q r hq hq' hr hr' x (hx x hxs).1)).trans_eq ?_
  rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg q), mul_div_assoc]

end Arcs

/-- Paper: §7, Theorem 7.3, pp. 42–43 ($\mathcal{I}_{Q_0, K_0}$ bound).
For any positive primitive null vector `v` (in particular `Sec3.swapCoord j v₀` for all
`j : Fin 4`) and any `P : Sec3.CircleParams`, there exist $\eta > 0$ and $C > 0$ (independent
of `Υ`) such that for every smooth weight `Υ` there exists $N_0 \ge 1$ with
$$\mathcal{I}_{Q_0, K_0} \le C\, N\, T^{2(\delta - 1)} N^{-\eta} \qquad (N \ge N_0).$$ -/
theorem theorem_7_3_IQ0K0 {v : Fin 4 → ℤ} (hv : IsPosPrimNull v) (P : Sec3.CircleParams) :
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧
      ∀ Υ : Sec3.SmoothWeight, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        Sec3.IQ0K0 v Υ P N ≤
          C * (N : ℝ) * Sec3.paramT N ^ (2 * (Sec3.delta - 1)) * (N : ℝ) ^ (-η) := by
  refine minor_arc_estimate hv P (fun N _ => Set.Ioo (-(P.K₀ N / N)) (P.K₀ N / N))
    (fun N x => |x * N / P.K₀ N|) (fun _ _ => measurableSet_Ioo)
    (fun N q hn hq hq' x hx => ?_)
  have hQ := one_pos.trans_le (Q_range P hn).1
  have hk : 0 < P.K₀ N := sq_pos_of_pos hQ
  have hn' : 0 < (N : ℝ) := by positivity
  have hh := abs_lt.mpr hx
  have e : x * N / P.K₀ N = (N : ℝ) / P.K₀ N * x := by ring
  refine ⟨hh.trans_le (arc_width P hn hq hq'), abs_nonneg _, ?_, le_of_eq (congrArg abs e)⟩
  rw [abs_div, abs_mul, abs_of_pos hn', abs_of_pos hk, div_le_one hk]
  exact ((lt_div_iff₀ hn').mp hh).le

/-- Paper: §7, Theorem 7.3, pp. 42–43 ($\mathcal{I}_{Q_0}$ bound).
For any positive primitive null vector `v` (in particular `Sec3.swapCoord j v₀` for all
`j : Fin 4`) and any `P : Sec3.CircleParams`, there exist $\eta > 0$ and $C > 0$ (independent
of `Υ`) such that for every smooth weight `Υ` there exists $N_0 \ge 1$ with
$$\mathcal{I}_{Q_0} \le C\, N\, T^{2(\delta - 1)} N^{-\eta} \qquad (N \ge N_0).$$
Note: the printed `+ Q₀ M` on p. 43 is a valid upper bound since
$\int_{K_0/N}^{1/(qM)} \beta^{-2}\,d\beta = N/K_0 - qM \le N/K_0 \le N/K_0 + Q_0 M$. -/
theorem theorem_7_3_IQ0 {v : Fin 4 → ℤ} (hv : IsPosPrimNull v) (P : Sec3.CircleParams) :
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧
      ∀ Υ : Sec3.SmoothWeight, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        Sec3.IQ0 v Υ P N ≤
          C * (N : ℝ) * Sec3.paramT N ^ (2 * (Sec3.delta - 1)) * (N : ℝ) ^ (-η) := by
  let s := fun N q : ℕ => {x : ℝ | P.K₀ N / N < |x| ∧ |x| < 1 / (q * Sec3.paramM N)}
  have hs (N q : ℕ) : MeasurableSet (s N q) :=
    (isOpen_lt continuous_const continuous_abs).measurableSet.inter
      (isOpen_lt continuous_abs continuous_const).measurableSet
  have hw (N q : ℕ) (hn : 1 ≤ N) (_ : 1 ≤ q) (_ : (q : ℝ) < P.Q₀ N)
      (x : ℝ) (hx : x ∈ s N q) :
      |x| < 1 / (q * Sec3.paramM N) ∧ (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1 ∧
        1 ≤ |((N : ℝ) / P.K₀ N) * x| := by
    have hk : 0 < P.K₀ N := sq_pos_of_pos (one_pos.trans_le (Q_range P hn).1)
    have hn' : 0 < (N : ℝ) := by positivity
    refine ⟨hx.2, zero_le_one, le_rfl, ?_⟩
    rw [abs_mul, abs_of_pos (div_pos hn' hk), div_mul_eq_mul_div, one_le_div hk, mul_comm]
    exact ((div_lt_iff₀ hn').mp hx.1).le
  simpa only [Sec3.IQ0, s, one_pow, one_mul] using
    minor_arc_estimate hv P s (fun _ _ => 1) hs hw

/-- Paper: §7, Theorem 7.3, pp. 42–43 (combined bound matching `Sec3.arcBounds`).
For any positive primitive null vector `v` (in particular `Sec3.swapCoord j v₀` for all
`j : Fin 4`, errata `E-207`) and any `P : Sec3.CircleParams`, there exist $\eta > 0$ and
$C > 0$ (quantified before `∀ Υ : Sec3.SmoothWeight`, matching `Sec3.arcBounds` and
`Sec3.parseval_ENU_le`) such that for every smooth weight `Υ` there exists $N_0 \ge 1$ with
$$\mathcal{I}_{Q_0, K_0} + \mathcal{I}_{Q_0} \le C\, N\, T^{2(\delta - 1)} N^{-\eta}
\qquad (N \ge N_0).$$ -/
theorem theorem_7_3 {v : Fin 4 → ℤ} (hv : IsPosPrimNull v) (P : Sec3.CircleParams) :
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧
      ∀ Υ : Sec3.SmoothWeight, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        Sec3.IQ0K0 v Υ P N + Sec3.IQ0 v Υ P N ≤
          C * (N : ℝ) * Sec3.paramT N ^ (2 * (Sec3.delta - 1)) * (N : ℝ) ^ (-η) := by
  obtain ⟨a, C, ha, hC, h⟩ := theorem_7_3_IQ0K0 hv P
  obtain ⟨b, D, hb, hD, h'⟩ := theorem_7_3_IQ0 hv P
  refine ⟨min a b, C + D, lt_min ha hb, add_pos hC hD, fun Υ => ?_⟩
  obtain ⟨n, hn, hn'⟩ := h Υ
  obtain ⟨m, hm, hm'⟩ := h' Υ
  refine ⟨max n m, le_max_of_le_left hn, fun N hN => ?_⟩
  obtain ⟨hnN, hmN⟩ := max_le_iff.mp hN
  have hx : (1 : ℝ) ≤ N := by exact_mod_cast hn.trans hnN
  have ht : 0 < Sec3.paramT N := Real.rpow_pos_of_pos (by linarith) _
  rw [add_mul, add_mul, add_mul]
  refine add_le_add ((hn' N hnN).trans ?_) ((hm' N hmN).trans ?_)
  · exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx (neg_le_neg (min_le_left _ _))) (by positivity)
  · exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx (neg_le_neg (min_le_right _ _))) (by positivity)

/-! ### 5. Joint non-vacuity witnesses -/

section Witness
open MeasureTheory Sec5b

-- At scale four the support of this bump contains only the lattice value six.
private theorem exists_single_weight :
    ∃ Υ : Sec3.SmoothWeight, Υ (3 / 2) ≠ 0 ∧ ∀ k : ℤ, Υ (k / 4) ≠ 0 → k = 6 := by
  let b : ContDiffBump (3 / 2 : ℝ) := ⟨1 / 20, 1 / 10, by norm_num, by norm_num⟩
  have hs : tsupport (b.normed volume) ⊆ Set.Icc 1 2 := by
    rw [b.tsupport_normed_eq, Real.closedBall_eq_Icc]
    exact Set.Icc_subset_Icc (by norm_num [b]) (by norm_num [b])
  refine ⟨⟨b.normed volume, b.contDiff_normed, b.nonneg_normed, hs, b.integral_normed⟩, ?_, ?_⟩
  · exact Function.mem_support.mp (show 3 / 2 ∈ Function.support (b.normed volume) by
      rw [b.support_normed_eq]
      exact Metric.mem_ball_self b.rOut_pos)
  · intro k hk
    have hm : (k : ℝ) / 4 ∈ Function.support (b.normed volume) := Function.mem_support.mpr hk
    rw [b.support_normed_eq, Real.ball_eq_Ioo] at hm
    dsimp only [b] at hm
    have h₁ : (5 : ℤ) < k := by exact_mod_cast (by linarith [hm.1] : (5 : ℝ) < k)
    have h₂ : k < (7 : ℤ) := by exact_mod_cast (by linarith [hm.2] : (k : ℝ) < 7)
    omega

private theorem single_Rhat_ne (Υ : Sec3.SmoothWeight) (hc : Υ (3 / 2) ≠ 0)
    (h : ∀ k : ℤ, Υ (k / 4) ≠ 0 → k = 6) {u : ℕ} (hu : (u : ℤ) ∣ 6) (θ : ℝ) :
    Rhat_fu sumSqForm.form Υ 4 u θ ≠ 0 := by
  rw [Rhat_fu, finsum_eq_single _ ((3, 6) : ℤ × ℤ)]
  · dsimp only
    rw [ite_eq_left (show (u : ℤ) ∣ 2 * 3 ∧ (u : ℤ) ∣ 6 from ⟨hu, hu⟩)]
    norm_num [show (2 : ℝ) * 3 / 4 = 3 / 2 by norm_num, show (6 : ℝ) / 4 = 3 / 2 by norm_num,
      hc, eChar, Complex.exp_ne_zero]
  · intro z hz
    split
    · have hw : Υ (2 * (z.1 : ℝ) / 4) * Υ ((z.2 : ℝ) / 4) = 0 := by
        by_contra hh
        have hx := h (2 * z.1) (by push_cast; exact left_ne_zero_of_mul hh)
        exact hz (Prod.ext (by omega) (h _ (right_ne_zero_of_mul hh)))
      rw [hw, Complex.ofReal_zero, zero_mul]
    · rfl

private theorem witness_phase_pos {x y : ℝ} (hx : 4 ≤ x ∧ x ≤ 2 * 4) (hy : 4 ≤ y ∧ y ≤ 2 * 4) :
    0 < (eChar (1 / 10000 * evalReal sumSqForm.form x y - 1 / 100 * x - 0 * y)).re := by
  let t := 1 / 10000 * evalReal sumSqForm.form x y - 1 / 100 * x - 0 * y
  have ht : -(1 / 4) < t ∧ t < 1 / 4 := by
    norm_num [t, evalReal, sumSqForm]
    constructor <;> nlinarith [hx.1, hx.2, hy.1, hy.2]
  have h : (eChar t).re = Real.cos (2 * Real.pi * t) := by
    rw [eChar, show (2 : ℂ) * Real.pi * Complex.I * t =
      ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.exp_ofReal_mul_I_re _
  refine h.symm ▸ Real.cos_pos_of_mem_Ioo ?_
  constructor <;> nlinarith [ht.1, ht.2, Real.pi_pos]

private theorem single_Jf_ne (Υ : Sec3.SmoothWeight) (hc : Υ (3 / 2) ≠ 0) :
    Jf sumSqForm.form Υ 4 (1 / 10000) (1 / 100) 0 ≠ 0 := by
  let G := fun p : ℝ × ℝ => ((Υ (p.1 / 4) * Υ (p.2 / 4) : ℝ) : ℂ) *
    eChar (1 / 10000 * evalReal sumSqForm.form p.1 p.2 - 1 / 100 * p.1 - 0 * p.2)
  obtain ⟨hg, hs⟩ : ContDiff ℝ 3 G ∧ HasCompactSupport G :=
    phase_regular sumSqForm.form Υ (by norm_num : (0 : ℝ) < 4) (1 / 10000) (1 / 100) 0
  have hi : Integrable G := hg.continuous.integrable_of_hasCompactSupport hs
  have hp (p : ℝ × ℝ) (h : Υ (p.1 / 4) * Υ (p.2 / 4) ≠ 0) : 0 < (G p).re := by
    dsimp only [G]
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul (eChar _).im, sub_zero]
    have h₄ : (0 : ℝ) < 4 := by norm_num
    exact mul_pos (lt_of_le_of_ne (mul_nonneg (Υ.nonneg _) (Υ.nonneg _)) h.symm)
      (witness_phase_pos (weight_mem Υ h₄ (left_ne_zero_of_mul h))
        (weight_mem Υ h₄ (right_ne_zero_of_mul h)))
  have hn : 0 ≤ fun p => (G p).re := by
    intro p
    by_cases h : Υ (p.1 / 4) * Υ (p.2 / 4) = 0
    · simp only [Pi.zero_apply, G, h, Complex.ofReal_zero, zero_mul, Complex.zero_re, le_refl]
    · exact (hp p h).le
  have hx := hp (6, 6) (by norm_num [show (6 : ℝ) / 4 = 3 / 2 by norm_num, hc])
  have hpos : 0 < (∫ p, G p).re := by
    rw [show (∫ p, G p).re = ∫ p, (G p).re from (Complex.reCLM.integral_comp_comm hi).symm]
    exact integral_pos_of_integrable_nonneg_ne_zero (Complex.continuous_re.comp hg.continuous)
      hi.re hn hx.ne'
  exact fun h => hpos.ne' (congrArg Complex.re h)

end Witness

/-- Joint non-vacuity witness for §7 (Lemma 7.1, non-stationary and stationary phase bounds, and
Proposition 7.2): all hypotheses of `lemma_7_1_even`, `lemma_7_1_odd_odd`, `lemma_7_1_odd_even`,
`norm_Jf_le_stationary`, `norm_Jf_nonstationary`, and `prop_7_2` are jointly satisfiable with
nonzero `evalReal`, `Jf` (both at zero and on the non-stationary domain), and `Rhat_fu` (at zero
and at the tested shifted phases `r / q + β` for both even and odd $u$, and both odd and even
$q_0$). -/
theorem joint_witness_prop_7_2 :
    ∃ (Υ : Sec3.SmoothWeight) (K₁ : ℝ) (frakF : Sec5b.ShiftedQuadForm)
      (X T : ℝ) (u_even u_odd q_odd q_even r : ℕ) (β : ℝ),
      0 < K₁ ∧ frakF.IsValid ∧ 0 < X ∧ 0 < T ∧
      T / 100 < (frakF.shift : ℝ) ∧
      |(frakF.form.A : ℝ)| ≤ K₁ * T ∧ |(frakF.form.B : ℝ)| ≤ K₁ * T ∧
        |(frakF.form.C : ℝ)| ≤ K₁ * T ∧
      1 ≤ u_even ∧ Even u_even ∧ Odd u_odd ∧
      1 ≤ q_odd ∧ (q_odd : ℝ) ≤ X ∧ Odd (q0Val q_odd u_odd) ∧
      1 ≤ q_even ∧ (q_even : ℝ) ≤ X ∧ Even (q0Val q_even u_odd) ∧
      Nat.Coprime r q_odd ∧ Nat.Coprime r q_even ∧
      β ≠ 0 ∧ |β| ≤ 1 / ((q_even : ℝ) * X * T) ∧
      evalReal frakF.form 1 1 ≠ 0 ∧
      Jf frakF.form Υ X 0 0 0 ≠ 0 ∧
      Rhat_fu frakF.form Υ X u_even 0 ≠ 0 ∧
      Rhat_fu frakF.form Υ X u_odd 0 ≠ 0 ∧
      16 * |β| * X * (K₁ * T) ≤ (1 : ℝ) / 100 ∧
      Jf frakF.form Υ X β (1 / 100) 0 ≠ 0 ∧
      ∀ q ∈ ({q_even, q_odd} : Finset ℕ), |β| ≤ 1 / ((q : ℝ) * X * T) ∧
        ∀ u ∈ ({u_even, u_odd} : Finset ℕ),
          Rhat_fu frakF.form Υ X u ((r : ℝ) / q + β) ≠ 0 := by
  obtain ⟨Υ, hc, h⟩ := exists_single_weight
  have he (θ : ℝ) := single_Rhat_ne Υ hc h (u := 2) (by decide) θ
  have ho (θ : ℝ) := single_Rhat_ne Υ hc h (u := 1) (by decide) θ
  refine ⟨Υ, 1, Sec5b.sumSqForm, 4, 1, 2, 1, 3, 2, 1, 1 / 10000, one_pos, Sec5b.sumSqForm_isValid,
    by norm_num, one_pos, ?_, ?_, ?_, ?_, by decide, by decide, by decide, by decide, by norm_num,
    by decide, by decide, by norm_num, by decide, by decide, by decide, by norm_num, by norm_num,
    ?_, ?_, he 0, ho 0, by norm_num, single_Jf_ne Υ hc, ?_⟩
  · norm_num [Sec5b.sumSqForm]
  · norm_num [Sec5b.sumSqForm]
  · norm_num [Sec5b.sumSqForm]
  · norm_num [Sec5b.sumSqForm]
  · norm_num [evalReal, Sec5b.sumSqForm]
  · rw [Jf_zero _ _ (by norm_num)]
    norm_num
  · intro q hq
    constructor
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl <;> norm_num
    · intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact he _
      · exact ho _

/-- Joint non-vacuity witness for Theorem 7.3: for every `P : Sec3.CircleParams` with `4 ≤ P.C`,
there exist a primitive root quadruple `v`, a non-fourth coordinate slot `j ≠ 3`, a smooth weight
`Υ`, and a scale `N > 1` such that `w = Sec3.swapCoord j v` satisfies `IsPosPrimNull w`,
`familyPairs w P N` is nonempty, and both minor-arc integrals `IQ0K0 w Υ P N` and `IQ0 w Υ P N`
are strictly positive. -/
theorem joint_witness_theorem_7_3 (P : Sec3.CircleParams) (hC : 4 ≤ P.C) :
    ∃ (v : Fin 4 → ℤ) (j : Fin 4) (Υ : Sec3.SmoothWeight) (N : ℕ),
      let w := Sec3.swapCoord j v
      IsPrimitiveRootQuadruple v ∧ j ≠ 3 ∧ IsPosPrimNull w ∧ 1 < N ∧
      (Sec3.familyPairs w P N).Nonempty ∧
      0 < Sec3.IQ0K0 w Υ P N ∧ 0 < Sec3.IQ0 w Υ P N := by
  obtain ⟨v, j, Υ, N, _, _, hv, hj, hn, -, -, -, -, -, hp, -, -, -, -,
    -, -, -, -, -, -, -, -, h₁, h₂, -⟩ := Sec3.joint P hC
  exact ⟨v, j, Υ, N, hv, hj, isPosPrimNull_swapCoord hv j, hn, hp, h₁, h₂⟩

end Apollonian.Sec7
