module

public import Apollonian.Sec7
import Apollonian.Sec7_Imports

/-!
# Section 7: Printed Claims False as Stated (`Apollonian.Sec7_Printed`)

Leaf module (nothing imports it) recording exact printed claims from Section 7 of
Bourgain and Kontorovich (with Appendix by Varjú), *On the local-global conjecture for
integral Apollonian gaskets* (Invent. Math., 2013), that are false as printed under the
§1.4 convention that implicit constants depend at most on the fixed gasket `v₀`, together
with their outright refutations (zero `sorry`, standard Lean axioms only; errata `E-701`).

1. `Printed.prop_7_2` — Proposition 7.2, eq. (7.6), p. 42, read with the §1.4 uniform-in-`Υ`
   constant (`∃ C` before `∀ Υ`) on the true Apollonian family `familyPairs v P N`, even
   `1 ≤ u < P.U N`, reduced fraction `1 ≤ q < P.Q₀ N`, `r < q`, `Nat.Coprime r q`, and
   punctured arc `0 < |β| < 1 / (q * paramM N)`. Refuted outright for EVERY `P : CircleParams`
   (`Printed.prop_7_2_false`).
2. `Printed.eq_7_8` — Stationary phase bound eq. (7.8), p. 42, read with the §1.4
   uniform-in-`Υ` constant (and gasket-dependent cutoff `D > 0`) on the same family and arc
   domain for modes `max |n| |m| ≤ D * |β| * T * X * (u * q₀)`. Refuted outright for EVERY
   `P : CircleParams` (`Printed.eq_7_8_false`).

Both refutations use the Fig. 1 root quadruple `fig1Root = (-11, 21, 24, 28)` and the
parabolic family `(A^n, B^m)` with `A = S₁ S₂`, `B = S₃ S₄`, `n = ⌊√(3 T₁ / 16)⌋`,
`m = ⌊√(3 T₂ / 16)⌋`, `q = 1`, `r = 0`, `u = 2`, `β = L / N`, and a narrow mass-1
`ContDiffBump` weight centered at `3 / 2` of outer radius `1 / (10000 L)`.
-/

public section

namespace Apollonian.Sec7

open Sec3

/-! ### 1. Exact Printed Claims Under §1.4 Uniform-in-`Υ` Convention (False as Stated) -/

/-- Paper: §7, Proposition 7.2, eq. (7.6), p. 42, with §1.4, p. 4 (EXACT PRINTED CLAIM — FALSE,
errata `E-701`). Reading the implicit constant in (7.6) as independent of the fixed smooth weight
`Υ : SmoothWeight` (`∃ C` before `∀ Υ`, even allowing a weight-dependent threshold `N₀(Υ)`) fails
on the true Apollonian family and punctured minor-arc domain for every `P : CircleParams`. -/
@[expose] def Printed.prop_7_2 (P : CircleParams) : Prop :=
  ∀ v, IsPrimitiveRootQuadruple v →
  ∃ C : ℝ, 0 < C ∧ ∀ Υ : SmoothWeight, ∃ N₀ : ℕ, 1 ≤ N₀ ∧
  ∀ N : ℕ, N₀ ≤ N → ∀ p ∈ familyPairs v P N,
  ∀ u q r : ℕ, 1 ≤ u → Even u → (u : ℝ) < P.U N →
    1 ≤ q → (q : ℝ) < P.Q₀ N → r < q → Nat.Coprime r q →
  ∀ β : ℝ, β ≠ 0 → |β| < 1 / ((q : ℝ) * paramM N) →
    ‖Rhat_fu (Sec5b.tag v p).form Υ (paramX N) u ((r : ℝ) / q + β)‖ ≤
      C * (u : ℝ) * (Real.sqrt (q : ℝ) * |β| * paramT N)⁻¹

/-- Paper: §7, eq. (7.8), p. 42, with §1.4, p. 4 (EXACT PRINTED CLAIM — FALSE, errata `E-701`).
Reading the stationary-phase constant in (7.8) as independent of the smooth weight `Υ` (`∃ D C`
inside `∀ v` and before `∀ Υ`, even allowing a gasket-dependent cutoff `D > 0` and a
weight-dependent threshold `N₀(Υ)`) fails on the true Apollonian family and punctured minor-arc
domain for every `P : CircleParams` (already at the zero mode `(n, m) = (0, 0)`). -/
@[expose] def Printed.eq_7_8 (P : CircleParams) : Prop :=
  ∀ v, IsPrimitiveRootQuadruple v →
  ∃ D C : ℝ, 0 < D ∧ 0 < C ∧ ∀ Υ : SmoothWeight, ∃ N₀ : ℕ, 1 ≤ N₀ ∧
  ∀ N : ℕ, N₀ ≤ N → ∀ p ∈ familyPairs v P N,
  ∀ u q r : ℕ, 1 ≤ u → Even u → (u : ℝ) < P.U N →
    1 ≤ q → (q : ℝ) < P.Q₀ N → r < q → Nat.Coprime r q →
  ∀ β : ℝ, β ≠ 0 → |β| < 1 / ((q : ℝ) * paramM N) →
    let f := (Sec5b.tag v p).form
    let X := paramX N
    let T := paramT N
    let d := (u : ℝ) * (q0Val q u : ℝ)
    ∀ n m : ℤ, max |(n : ℝ)| |(m : ℝ)| ≤ D * |β| * T * X * d →
      let H := min (X ^ 2) (1 / (|β| * Real.sqrt |(f.disc : ℝ)|))
      ‖Jf f Υ X β (n / d) (m / d)‖ ≤ C * H ∧
        H ≤ C * min (X ^ 2) (1 / (|β| * T))

/-! ### 2. Parabolic Family `(A^n, B^m)` on Fig. 1 -/

section ParabolicFamilyHelpers

private def genA : Gamma := Sec5b.fig1S1S2

private def genB : Gamma := ⟨S3Unit * S4Unit, S3_mul_S4_mem_Gamma⟩

private def matA (n : ℕ) : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of ![
    ![2 * (n : ℤ) + 1, -2 * (n : ℤ), 4 * (n : ℤ) ^ 2 + 2 * (n : ℤ), 4 * (n : ℤ) ^ 2 + 2 * (n : ℤ)],
    ![2 * (n : ℤ), 1 - 2 * (n : ℤ), 4 * (n : ℤ) ^ 2 - 2 * (n : ℤ), 4 * (n : ℤ) ^ 2 - 2 * (n : ℤ)],
    ![0, 0, 1, 0],
    ![0, 0, 0, 1]
  ]

private def matB (m : ℕ) : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of ![
    ![1, 0, 0, 0],
    ![0, 1, 0, 0],
    ![4 * (m : ℤ) ^ 2 + 2 * (m : ℤ), 4 * (m : ℤ) ^ 2 + 2 * (m : ℤ), 2 * (m : ℤ) + 1, -2 * (m : ℤ)],
    ![4 * (m : ℤ) ^ 2 - 2 * (m : ℤ), 4 * (m : ℤ) ^ 2 - 2 * (m : ℤ), 2 * (m : ℤ), 1 - 2 * (m : ℤ)]
  ]

private theorem genA_val_eq : genA.val.val = matA 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private theorem genB_val_eq : genB.val.val = matB 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private theorem genA_pow_val (n : ℕ) : (genA ^ n).val.val = matA n := by
  induction n with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  | succ n ih =>
    have hmul : (genA ^ (n + 1)).val.val = (genA ^ n).val.val * genA.val.val := by
      rw [pow_succ]; rfl
    rw [hmul, ih, genA_val_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, matA] <;> ring

private theorem genB_pow_val (m : ℕ) : (genB ^ m).val.val = matB m := by
  induction m with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  | succ m ih =>
    have hmul : (genB ^ (m + 1)).val.val = (genB ^ m).val.val * genB.val.val := by
      rw [pow_succ]; rfl
    rw [hmul, ih, genB_val_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, matB] <;> ring

private theorem frobNormInt_genA_pow (n : ℕ) :
    frobNormInt (genA ^ n).val.val = 8 * (n : ℝ) ^ 2 + 2 := by
  rw [genA_pow_val]
  unfold frobNormInt frobNorm frobNormSq
  have hsq : ∑ i : Fin 4, ∑ j : Fin 4,
      (((matA n).map (Int.cast : ℤ → ℝ)) i j) ^ 2 = (8 * (n : ℝ) ^ 2 + 2) ^ 2 := by
    simp only [Fin.sum_univ_four, Matrix.map_apply, matA, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    push_cast
    ring
  rw [hsq]
  exact Real.sqrt_sq (by positivity)

private theorem frobNormInt_genB_pow (m : ℕ) :
    frobNormInt (genB ^ m).val.val = 8 * (m : ℝ) ^ 2 + 2 := by
  rw [genB_pow_val]
  unfold frobNormInt frobNorm frobNormSq
  have hsq : ∑ i : Fin 4, ∑ j : Fin 4,
      (((matB m).map (Int.cast : ℤ → ℝ)) i j) ^ 2 = (8 * (m : ℝ) ^ 2 + 2) ^ 2 := by
    simp only [Fin.sum_univ_four, Matrix.map_apply, matB, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    push_cast
    ring
  rw [hsq]
  exact Real.sqrt_sq (by positivity)

private theorem vGamma_genA_genB_fig1 (n m : ℕ) :
    let v := vGamma fig1Root (genA ^ n * genB ^ m)
    v 0 = -11 - 64 * (n : ℤ) + (4 * (n : ℤ) ^ 2 + 2 * (n : ℤ)) * (80 * (m : ℤ) ^ 2 - 16 * (m : ℤ) + 52) ∧
    v 1 = 21 - 64 * (n : ℤ) + (4 * (n : ℤ) ^ 2 - 2 * (n : ℤ)) * (80 * (m : ℤ) ^ 2 - 16 * (m : ℤ) + 52) ∧
    v 2 = 40 * (m : ℤ) ^ 2 + 12 * (m : ℤ) + 24 ∧
    v 3 = 40 * (m : ℤ) ^ 2 - 28 * (m : ℤ) + 28 := by
  have hmul : vGamma fig1Root (genA ^ n * genB ^ m) =
      (matA n).mulVec ((matB m).mulVec fig1Root) := by
    unfold vGamma
    have hval : (genA ^ n * genB ^ m).val.val = (genA ^ n).val.val * (genB ^ m).val.val := rfl
    rw [hval, genA_pow_val, genB_pow_val, Matrix.mulVec_mulVec]
  dsimp only
  rw [hmul]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, matA, matB, fig1Root,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring)

private theorem tag_genA_genB_coeffs (n m : ℕ) :
    let t := Sec5b.tag fig1Root (genA ^ n, genB ^ m)
    t.shift = -11 - 64 * (n : ℤ) +
      (4 * (n : ℤ) ^ 2 + 2 * (n : ℤ)) * (80 * (m : ℤ) ^ 2 - 16 * (m : ℤ) + 52) ∧
    t.form.A = 640 * (n : ℤ) ^ 2 * (m : ℤ) ^ 2 - 128 * (n : ℤ) ^ 2 * (m : ℤ) +
      416 * (n : ℤ) ^ 2 - 128 * (n : ℤ) + 10 ∧
    t.form.B = 320 * (n : ℤ) ^ 2 * (m : ℤ) ^ 2 - 64 * (n : ℤ) ^ 2 * (m : ℤ) +
      208 * (n : ℤ) ^ 2 - 64 * (n : ℤ) - 20 * (m : ℤ) + 7 ∧
    t.form.C = 320 * (n : ℤ) ^ 2 * (m : ℤ) ^ 2 + 160 * (n : ℤ) * (m : ℤ) ^ 2 -
      64 * (n : ℤ) ^ 2 * (m : ℤ) - 32 * (n : ℤ) * (m : ℤ) + 208 * (n : ℤ) ^ 2 +
      40 * (n : ℤ) + 40 * (m : ℤ) ^ 2 - 28 * (m : ℤ) + 17 := by
  obtain ⟨hv0, hv1, hv2, hv3⟩ := vGamma_genA_genB_fig1 n m
  have h2B := two_mul_BGamma fig1Root_isPrimitiveRootQuadruple.1 (genA ^ n * genB ^ m)
  change aGamma fig1Root (genA ^ n * genB ^ m) = _ ∧
    AGamma fig1Root (genA ^ n * genB ^ m) = _ ∧
    BGamma fig1Root (genA ^ n * genB ^ m) = _ ∧
    CGamma fig1Root (genA ^ n * genB ^ m) = _
  unfold aGamma bGamma cGamma dGamma at h2B
  unfold AGamma CGamma aGamma bGamma dGamma
  rw [hv0, hv1, hv2, hv3] at h2B
  rw [hv0, hv1, hv3]
  refine ⟨rfl, by ring, by linarith, by ring⟩

private theorem norm_window_floor {S : ℝ} (hS : 1000 < S) :
    let k : ℕ := ⌊Real.sqrt (3 * S / 16)⌋₊
    (10 : ℝ) ≤ (k : ℝ) ∧
    S < 8 * (k : ℝ) ^ 2 + 2 ∧
    8 * (k : ℝ) ^ 2 + 2 < 2 * S ∧
    (k : ℝ) ^ 2 ≤ 3 * S / 16 ∧
    S / 9 ≤ (k : ℝ) ^ 2 := by
  set r : ℝ := Real.sqrt (3 * S / 16)
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = 3 * S / 16 := Real.sq_sqrt (by linarith)
  have hr_gt11 : 11 < r := by
    have h121 : (11 : ℝ) ^ 2 < 3 * S / 16 := by linarith
    have hsq : (11 : ℝ) ^ 2 < r ^ 2 := by linarith
    nlinarith
  set k : ℕ := ⌊r⌋₊
  have hk_le : (k : ℝ) ≤ r := Nat.floor_le hr_nonneg
  have hk_gt : r - 1 < (k : ℝ) := Nat.sub_one_lt_floor r
  have hk_ge10 : (10 : ℝ) ≤ (k : ℝ) := by linarith
  have hk_sq_le : (k : ℝ) ^ 2 ≤ 3 * S / 16 := by nlinarith
  have h10r : 10 * r < 11 * (k : ℝ) := by linarith
  have hk_sq_gt : 100 * (3 * S / 16) < 121 * (k : ℝ) ^ 2 := by nlinarith
  refine ⟨hk_ge10, by linarith, by linarith, hk_sq_le, by linarith⟩

private theorem pair_mem_familyPairs_and_bounds (P : CircleParams) {N : ℕ}
    (hT1 : 1000 < P.T₁ N) (hT2 : 1000 < P.T₂ N) :
    let n : ℕ := ⌊Real.sqrt (3 * P.T₁ N / 16)⌋₊
    let m : ℕ := ⌊Real.sqrt (3 * P.T₂ N / 16)⌋₊
    let p : Gamma × Gamma := (genA ^ n, genB ^ m)
    let f := (Sec5b.tag fig1Root p).form
    let T := paramT N
    p ∈ familyPairs fig1Root P N ∧
    0 ≤ (f.A : ℝ) ∧ (f.A : ℝ) ≤ 25 * T ∧
    0 ≤ (f.B : ℝ) ∧ (f.B : ℝ) ≤ 15 * T ∧
    0 ≤ (f.C : ℝ) ∧ (f.C : ℝ) ≤ 15 * T ∧
    2 * T ≤ Real.sqrt |(f.disc : ℝ)| := by
  obtain ⟨hn10, hn_lo, hn_hi, hn_sq_le, hn_sq_ge⟩ := norm_window_floor hT1
  obtain ⟨hm10, hm_lo, hm_hi, hm_sq_le, hm_sq_ge⟩ := norm_window_floor hT2
  set n : ℕ := ⌊Real.sqrt (3 * P.T₁ N / 16)⌋₊
  set m : ℕ := ⌊Real.sqrt (3 * P.T₂ N / 16)⌋₊
  set p : Gamma × Gamma := (genA ^ n, genB ^ m)
  obtain ⟨ha_eq, hA_eq, hB_eq, hC_eq⟩ := tag_genA_genB_coeffs n m
  have hT_eq : P.T₁ N * P.T₂ N = paramT N := P.T₁_mul_T₂ (Nat.cast_nonneg N)
  have hT_pos : 0 < paramT N := by
    rw [← hT_eq]; positivity
  have hnm_le : (n : ℝ) ^ 2 * (m : ℝ) ^ 2 ≤ 9 / 256 * paramT N := by
    rw [← hT_eq]
    have h1 := mul_le_mul hn_sq_le hm_sq_le (sq_nonneg _) (by linarith)
    linarith
  have hnm_ge : paramT N / 81 ≤ (n : ℝ) ^ 2 * (m : ℝ) ^ 2 := by
    rw [← hT_eq]
    have h1 := mul_le_mul hn_sq_ge hm_sq_ge (by linarith) (sq_nonneg _)
    linarith
  have ha_real : ((Sec5b.tag fig1Root p).shift : ℝ) =
      -11 - 64 * (n : ℝ) +
        (4 * (n : ℝ) ^ 2 + 2 * (n : ℝ)) * (80 * (m : ℝ) ^ 2 - 16 * (m : ℝ) + 52) := by
    exact_mod_cast ha_eq
  have hA_real : ((Sec5b.tag fig1Root p).form.A : ℝ) =
      640 * (n : ℝ) ^ 2 * (m : ℝ) ^ 2 - 128 * (n : ℝ) ^ 2 * (m : ℝ) +
        416 * (n : ℝ) ^ 2 - 128 * (n : ℝ) + 10 := by
    exact_mod_cast hA_eq
  have hB_real : ((Sec5b.tag fig1Root p).form.B : ℝ) =
      320 * (n : ℝ) ^ 2 * (m : ℝ) ^ 2 - 64 * (n : ℝ) ^ 2 * (m : ℝ) +
        208 * (n : ℝ) ^ 2 - 64 * (n : ℝ) - 20 * (m : ℝ) + 7 := by
    exact_mod_cast hB_eq
  have hC_real : ((Sec5b.tag fig1Root p).form.C : ℝ) =
      320 * (n : ℝ) ^ 2 * (m : ℝ) ^ 2 + 160 * (n : ℝ) * (m : ℝ) ^ 2 -
        64 * (n : ℝ) ^ 2 * (m : ℝ) - 32 * (n : ℝ) * (m : ℝ) + 208 * (n : ℝ) ^ 2 +
        40 * (n : ℝ) + 40 * (m : ℝ) ^ 2 - 28 * (m : ℝ) + 17 := by
    exact_mod_cast hC_eq
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hn10n : 10 * (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_right hn10 (le_of_lt hn_pos)
  have hm10m : 10 * (m : ℝ) ≤ (m : ℝ) ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_right hm10 (le_of_lt hm_pos)
  have hn2_ge : (100 : ℝ) ≤ (n : ℝ) ^ 2 := by linarith
  have hm2_ge : (100 : ℝ) ≤ (m : ℝ) ^ 2 := by linarith
  have hn2m_le : (n : ℝ) ^ 2 * (m : ℝ) ≤ (n : ℝ) ^ 2 * (m : ℝ) ^ 2 / 10 := by
    have := mul_le_mul_of_nonneg_left hm10m (sq_nonneg (n : ℝ))
    linarith
  have hnm2_le : (n : ℝ) * (m : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 * (m : ℝ) ^ 2 / 10 := by
    have := mul_le_mul_of_nonneg_right hn10n (sq_nonneg (m : ℝ))
    linarith
  have hn2_le : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 * (m : ℝ) ^ 2 / 100 := by
    have := mul_le_mul_of_nonneg_left hm2_ge (sq_nonneg (n : ℝ))
    linarith
  have hm2_le : (m : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 * (m : ℝ) ^ 2 / 100 := by
    have := mul_le_mul_of_nonneg_right hn2_ge (sq_nonneg (m : ℝ))
    linarith
  have hnm_prod_le : (n : ℝ) * (m : ℝ) ≤ (n : ℝ) ^ 2 * (m : ℝ) ^ 2 / 100 := by
    have := mul_le_mul hn10n hm10m (by positivity) (sq_nonneg (n : ℝ))
    linarith
  have hn_le : (n : ℝ) ≤ (n : ℝ) ^ 2 * (m : ℝ) ^ 2 / 1000 := by linarith
  have hm_le : (m : ℝ) ≤ (n : ℝ) ^ 2 * (m : ℝ) ^ 2 / 1000 := by linarith
  have h1_le : (1 : ℝ) ≤ (n : ℝ) ^ 2 * (m : ℝ) ^ 2 / 10000 := by linarith
  have ha_ge : 255 * ((n : ℝ) ^ 2 * (m : ℝ) ^ 2) ≤ ((Sec5b.tag fig1Root p).shift : ℝ) := by
    rw [ha_real]
    have hfac1 : 64 * (m : ℝ) ^ 2 ≤ 80 * (m : ℝ) ^ 2 - 16 * (m : ℝ) + 52 := by linarith
    have hfac2 : 4 * (n : ℝ) ^ 2 ≤ 4 * (n : ℝ) ^ 2 + 2 * (n : ℝ) := by linarith
    have hprod : 256 * ((n : ℝ) ^ 2 * (m : ℝ) ^ 2) ≤
        (4 * (n : ℝ) ^ 2 + 2 * (n : ℝ)) * (80 * (m : ℝ) ^ 2 - 16 * (m : ℝ) + 52) := by
      have := mul_le_mul hfac2 hfac1 (by positivity) (by positivity)
      linarith
    linarith
  have ha_ge_T : paramT N ≤ ((Sec5b.tag fig1Root p).shift : ℝ) := by linarith
  have hmem : p ∈ familyPairs fig1Root P N := by
    rw [mem_familyPairs]
    refine ⟨by linarith, ?_, ?_, ?_⟩
    · rw [frobNormInt_genA_pow]
      exact ⟨hn_lo, hn_hi⟩
    · change frobNormInt (genB ^ m).val.val ∈ Set.Ioo (P.T₂ N) (2 * P.T₂ N)
      rw [frobNormInt_genB_pow]
      exact ⟨hm_lo, hm_hi⟩
    · change P.T₁ N * P.T₂ N / 100 < ((Sec5b.tag fig1Root p).shift : ℝ)
      rw [hT_eq]
      linarith
  have hA_bounds : 0 ≤ ((Sec5b.tag fig1Root p).form.A : ℝ) ∧
      ((Sec5b.tag fig1Root p).form.A : ℝ) ≤ 25 * paramT N := by
    rw [hA_real]
    have hn2_nn : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg _
    have hn2m_nn : 0 ≤ (n : ℝ) ^ 2 * (m : ℝ) := by positivity
    constructor <;> linarith
  have hB_bounds : 0 ≤ ((Sec5b.tag fig1Root p).form.B : ℝ) ∧
      ((Sec5b.tag fig1Root p).form.B : ℝ) ≤ 15 * paramT N := by
    rw [hB_real]
    have hn2_nn : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg _
    have hn2m_nn : 0 ≤ (n : ℝ) ^ 2 * (m : ℝ) := by positivity
    constructor <;> linarith
  have hC_bounds : 0 ≤ ((Sec5b.tag fig1Root p).form.C : ℝ) ∧
      ((Sec5b.tag fig1Root p).form.C : ℝ) ≤ 15 * paramT N := by
    rw [hC_real]
    have hnm2_nn : 0 ≤ (n : ℝ) * (m : ℝ) ^ 2 := by positivity
    have hn2_nn : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg _
    have hm2_nn : 0 ≤ (m : ℝ) ^ 2 := sq_nonneg _
    have hn2m_nn : 0 ≤ (n : ℝ) ^ 2 * (m : ℝ) := by positivity
    have hnm_nn : 0 ≤ (n : ℝ) * (m : ℝ) := by positivity
    constructor <;> linarith
  have hdisc_ge : 2 * paramT N ≤ Real.sqrt |((Sec5b.tag fig1Root p).form.disc : ℝ)| := by
    have hdisc_int : (Sec5b.tag fig1Root p).form.disc =
        -4 * (Sec5b.tag fig1Root p).shift ^ 2 := by
      exact discriminant_fGamma fig1Root_isPrimitiveRootQuadruple.1 (genA ^ n * genB ^ m)
    have hdisc_real : ((Sec5b.tag fig1Root p).form.disc : ℝ) =
        -(2 * ((Sec5b.tag fig1Root p).shift : ℝ)) ^ 2 := by
      have : ((Sec5b.tag fig1Root p).form.disc : ℝ) =
          -4 * ((Sec5b.tag fig1Root p).shift : ℝ) ^ 2 := by exact_mod_cast hdisc_int
      linarith
    rw [hdisc_real, abs_neg, abs_of_nonneg (sq_nonneg _), Real.sqrt_sq (by linarith)]
    linarith
  exact ⟨hmem, hA_bounds.1, hA_bounds.2, hB_bounds.1, hB_bounds.2, hC_bounds.1, hC_bounds.2, hdisc_ge⟩

end ParabolicFamilyHelpers

/-! ### 3. Narrow Mass-1 Smooth Bump Weight Centered at `3 / 2` -/

section NarrowBumpHelpers

private noncomputable def rho (L : ℝ) : ℝ := 1 / (10000 * L)

private theorem rho_pos {L : ℝ} (hL : 1 ≤ L) : 0 < rho L := by
  unfold rho; positivity

private theorem rho_le {L : ℝ} (hL : 1 ≤ L) : rho L ≤ 1 / 10000 := by
  unfold rho
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

private noncomputable def narrowBump (L : ℝ) (hL : 1 ≤ L) : ContDiffBump (3 / 2 : ℝ) where
  rIn := rho L / 2
  rOut := rho L
  rIn_pos := by have := rho_pos hL; linarith
  rIn_lt_rOut := by have := rho_pos hL; linarith

private noncomputable def narrowWeight (L : ℝ) (hL : 1 ≤ L) : SmoothWeight where
  toFun := (narrowBump L hL).normed MeasureTheory.volume
  contDiff := (narrowBump L hL).contDiff_normed
  nonneg := (narrowBump L hL).nonneg_normed
  tsupport_subset := by
    rw [(narrowBump L hL).tsupport_normed_eq, Real.closedBall_eq_Icc]
    intro x hx
    dsimp only [narrowBump] at hx
    have hr := rho_le hL
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  integral_eq_one := (narrowBump L hL).integral_normed

private theorem narrowWeight_mem_Icc_of_ne_zero {L : ℝ} (hL : 1 ≤ L) {x : ℝ}
    (hx : narrowWeight L hL x ≠ 0) :
    3 / 2 - rho L ≤ x ∧ x ≤ 3 / 2 + rho L := by
  have hmem : x ∈ tsupport (narrowWeight L hL) :=
    subset_tsupport _ (Function.mem_support.mpr hx)
  change x ∈ tsupport ((narrowBump L hL).normed MeasureTheory.volume) at hmem
  rw [(narrowBump L hL).tsupport_normed_eq, Real.closedBall_eq_Icc] at hmem
  exact hmem

private theorem narrowWeight_eq_const_on_plateau {L : ℝ} (hL : 1 ≤ L) {x : ℝ}
    (hlo : 3 / 2 - rho L / 2 ≤ x) (hhi : x ≤ 3 / 2 + rho L / 2) :
    narrowWeight L hL x = (∫ y : ℝ, narrowBump L hL y)⁻¹ := by
  change (narrowBump L hL).normed MeasureTheory.volume x = (∫ y : ℝ, narrowBump L hL y)⁻¹
  rw [ContDiffBump.normed_def]
  have hmem : x ∈ Metric.closedBall (3 / 2 : ℝ) (rho L / 2) := by
    rw [Real.closedBall_eq_Icc]
    exact ⟨hlo, hhi⟩
  have hone : narrowBump L hL x = 1 := (narrowBump L hL).one_of_mem_closedBall hmem
  rw [hone, one_div]

private theorem inv_integral_narrowBump_ge {L : ℝ} (hL : 1 ≤ L) :
    1 / (2 * rho L) ≤ (∫ y : ℝ, narrowBump L hL y)⁻¹ := by
  set b := narrowBump L hL
  set S : Set ℝ := Set.Icc (3 / 2 - rho L) (3 / 2 + rho L)
  have hpos : 0 < ∫ y : ℝ, b y := b.integral_pos
  have hint_b : MeasureTheory.Integrable b MeasureTheory.volume :=
    b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport
  have hvol_S : MeasureTheory.volume S = ENNReal.ofReal (2 * rho L) := by
    dsimp only [S]
    rw [Real.volume_Icc]
    congr 1
    ring
  have hint_ind : MeasureTheory.Integrable (S.indicator (fun _ => (1 : ℝ))) MeasureTheory.volume := by
    rw [MeasureTheory.integrable_indicator_iff measurableSet_Icc]
    exact MeasureTheory.integrableOn_const (by rw [hvol_S]; exact ENNReal.ofReal_ne_top)
  have hle_pt : ∀ y : ℝ, b y ≤ S.indicator (fun _ => (1 : ℝ)) y := by
    intro y
    by_cases hy : y ∈ S
    · rw [Set.indicator_of_mem hy]
      exact b.le_one
    · rw [Set.indicator_of_notMem hy]
      have hnot : y ∉ Metric.closedBall (3 / 2 : ℝ) (rho L) := by
        rwa [Real.closedBall_eq_Icc]
      have hnot_ts : y ∉ tsupport b := by
        rw [b.tsupport_eq]
        exact hnot
      have hzero : b y = 0 := image_eq_zero_of_notMem_tsupport hnot_ts
      rw [hzero]
  have hint_le : ∫ y : ℝ, b y ≤ 2 * rho L := by
    calc ∫ y : ℝ, b y
        ≤ ∫ y : ℝ, S.indicator (fun _ => (1 : ℝ)) y :=
          MeasureTheory.integral_mono hint_b hint_ind hle_pt
      _ = (MeasureTheory.volume S).toReal • (1 : ℝ) :=
          MeasureTheory.integral_indicator_const (1 : ℝ) measurableSet_Icc
      _ = 2 * rho L := by
          rw [hvol_S, ENNReal.toReal_ofReal (by have := rho_pos hL; linarith), smul_eq_mul, mul_one]
  rw [one_div]
  exact inv_anti₀ hpos hint_le

end NarrowBumpHelpers

/-! ### 4. Phase Rotation and Lower Bounds on `Rhat_fu` and `Jf` -/

section PhaseAndLowerBoundHelpers

private theorem norm_eChar (x : ℝ) : ‖eChar x‖ = 1 := by
  unfold eChar
  rw [show (2 : ℂ) * (Real.pi : ℂ) * Complex.I * (x : ℂ) =
      ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * x)

private theorem eChar_mul_eChar (x y : ℝ) : eChar x * eChar y = eChar (x + y) := by
  unfold eChar
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem eChar_re (x : ℝ) : (eChar x).re = Real.cos (2 * Real.pi * x) := by
  unfold eChar
  rw [show (2 : ℂ) * (Real.pi : ℂ) * Complex.I * (x : ℂ) =
      ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.exp_ofReal_mul_I_re (2 * Real.pi * x)

private theorem eChar_rotated_re_ge_half {f : Sec5b.BinaryQuadForm} {T X L β s t : ℝ}
    (hT : 0 < T) (hX : 0 < X) (hL : 1 ≤ L)
    (hA0 : 0 ≤ (f.A : ℝ)) (hA : (f.A : ℝ) ≤ 25 * T)
    (hB0 : 0 ≤ (f.B : ℝ)) (hB : (f.B : ℝ) ≤ 15 * T)
    (hC0 : 0 ≤ (f.C : ℝ)) (hC : (f.C : ℝ) ≤ 15 * T)
    (hβ : β = L / (T * X ^ 2))
    (hs : 3 / 2 - rho L ≤ s ∧ s ≤ 3 / 2 + rho L)
    (ht : 3 / 2 - rho L ≤ t ∧ t ≤ 3 / 2 + rho L) :
    let φ₀ := β * evalReal f (3 / 2 * X) (3 / 2 * X)
    (1 / 2 : ℝ) ≤ (eChar (-φ₀) * eChar (β * evalReal f (s * X) (t * X))).re := by
  dsimp only
  set φ₀ : ℝ := β * evalReal f (3 / 2 * X) (3 / 2 * X)
  rw [eChar_mul_eChar, eChar_re]
  set Δ : ℝ := -φ₀ + β * evalReal f (s * X) (t * X)
  have hΔ_eq : Δ = L / T *
      ((f.A : ℝ) * (s ^ 2 - (3 / 2 : ℝ) ^ 2) +
       2 * (f.B : ℝ) * (s * t - (3 / 2 : ℝ) * (3 / 2 : ℝ)) +
       (f.C : ℝ) * (t ^ 2 - (3 / 2 : ℝ) ^ 2)) := by
    dsimp only [Δ, φ₀, evalReal]
    rw [hβ]
    field_simp
    ring
  have hr_pos : 0 < rho L := rho_pos hL
  have hr_le : rho L ≤ 1 / 10000 := rho_le hL
  have hs_abs : |s - 3 / 2| ≤ rho L := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have ht_abs : |t - 3 / 2| ≤ rho L := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hs_sq : |s ^ 2 - (3 / 2 : ℝ) ^ 2| ≤ 4 * rho L := by
    rw [show s ^ 2 - (3 / 2 : ℝ) ^ 2 = (s - 3 / 2) * (s + 3 / 2) by ring, abs_mul]
    have hsum : |s + 3 / 2| ≤ 4 := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    nlinarith [abs_nonneg (s - 3 / 2)]
  have ht_sq : |t ^ 2 - (3 / 2 : ℝ) ^ 2| ≤ 4 * rho L := by
    rw [show t ^ 2 - (3 / 2 : ℝ) ^ 2 = (t - 3 / 2) * (t + 3 / 2) by ring, abs_mul]
    have hsum : |t + 3 / 2| ≤ 4 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    nlinarith [abs_nonneg (t - 3 / 2)]
  have hst : |s * t - (3 / 2 : ℝ) * (3 / 2 : ℝ)| ≤ 4 * rho L := by
    rw [show s * t - (3 / 2 : ℝ) * (3 / 2 : ℝ) = (s - 3 / 2) * t + (3 / 2 : ℝ) * (t - 3 / 2) by ring]
    have ht_bd : |t| ≤ 2 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    calc |(s - 3 / 2) * t + (3 / 2 : ℝ) * (t - 3 / 2)|
        ≤ |(s - 3 / 2) * t| + |(3 / 2 : ℝ) * (t - 3 / 2)| := abs_add_le _ _
      _ = |s - 3 / 2| * |t| + (3 / 2 : ℝ) * |t - 3 / 2| := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
      _ ≤ rho L * 2 + (3 / 2 : ℝ) * rho L := by nlinarith [abs_nonneg (s - 3 / 2), abs_nonneg t]
      _ ≤ 4 * rho L := by linarith
  have hΔ_abs : |Δ| ≤ 1 / 6 := by
    rw [hΔ_eq, abs_mul, abs_of_pos (div_pos (by linarith) hT)]
    have htri : |(f.A : ℝ) * (s ^ 2 - (3 / 2 : ℝ) ^ 2) +
        2 * (f.B : ℝ) * (s * t - (3 / 2 : ℝ) * (3 / 2 : ℝ)) +
        (f.C : ℝ) * (t ^ 2 - (3 / 2 : ℝ) ^ 2)| ≤ 280 * T * rho L := by
      have h1 := abs_add_le
        ((f.A : ℝ) * (s ^ 2 - (3 / 2 : ℝ) ^ 2) + 2 * (f.B : ℝ) * (s * t - (3 / 2 : ℝ) * (3 / 2 : ℝ)))
        ((f.C : ℝ) * (t ^ 2 - (3 / 2 : ℝ) ^ 2))
      have h2 := abs_add_le
        ((f.A : ℝ) * (s ^ 2 - (3 / 2 : ℝ) ^ 2))
        (2 * (f.B : ℝ) * (s * t - (3 / 2 : ℝ) * (3 / 2 : ℝ)))
      rw [abs_mul, abs_of_nonneg hA0] at h2
      rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 2 * (f.B : ℝ))] at h2
      rw [abs_mul, abs_of_nonneg hC0] at h1
      nlinarith
    have hprod : L / T * (280 * T * rho L) = 280 / 10000 := by
      unfold rho
      field_simp
    have hle1 : L / T * |(f.A : ℝ) * (s ^ 2 - (3 / 2 : ℝ) ^ 2) +
        2 * (f.B : ℝ) * (s * t - (3 / 2 : ℝ) * (3 / 2 : ℝ)) +
        (f.C : ℝ) * (t ^ 2 - (3 / 2 : ℝ) ^ 2)| ≤ L / T * (280 * T * rho L) :=
      mul_le_mul_of_nonneg_left htri (by positivity)
    linarith
  have hcos_eq : Real.cos (2 * Real.pi * Δ) = Real.cos (2 * Real.pi * |Δ|) := by
    rw [← Real.cos_abs (2 * Real.pi * Δ), abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  rw [hcos_eq]
  have harg_nonneg : 0 ≤ 2 * Real.pi * |Δ| := by positivity
  have harg_le : 2 * Real.pi * |Δ| ≤ Real.pi / 3 := by nlinarith [Real.pi_pos]
  calc (1 / 2 : ℝ) = Real.cos (Real.pi / 3) := Real.cos_pi_div_three.symm
    _ ≤ Real.cos (2 * Real.pi * |Δ|) :=
        Real.cos_le_cos_of_nonneg_of_le_pi harg_nonneg (by linarith [Real.pi_pos]) harg_le

private theorem Rhat_fu_support_subset (f : Sec5b.BinaryQuadForm) (Υ : SmoothWeight)
    {X : ℝ} (hX : 0 < X) (u : ℕ) (θ : ℝ) :
    Function.support (fun xy : ℤ × ℤ =>
      if (u : ℤ) ∣ 2 * xy.1 ∧ (u : ℤ) ∣ xy.2 then
        ((Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) : ℝ) : ℂ) *
          eChar (θ * (f.eval (2 * xy.1) xy.2 : ℝ))
      else 0) ⊆
    ((Finset.Icc (0 : ℤ) ⌈X⌉ ×ˢ Finset.Icc (0 : ℤ) ⌈2 * X⌉ : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := by
  intro xy hxy
  rw [Function.mem_support] at hxy
  have hne : Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) ≠ 0 := by
    intro h0
    apply hxy
    split_ifs <;> simp [h0]
  have h1 : Υ (2 * (xy.1 : ℝ) / X) ≠ 0 := left_ne_zero_of_mul hne
  have h2 : Υ ((xy.2 : ℝ) / X) ≠ 0 := right_ne_zero_of_mul hne
  have hm1 : 2 * (xy.1 : ℝ) / X ∈ Set.Icc (1 : ℝ) 2 :=
    Υ.tsupport_subset (subset_tsupport _ (Function.mem_support.mpr h1))
  have hm2 : (xy.2 : ℝ) / X ∈ Set.Icc (1 : ℝ) 2 :=
    Υ.tsupport_subset (subset_tsupport _ (Function.mem_support.mpr h2))
  rw [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  have hxlo : (0 : ℝ) ≤ (xy.1 : ℝ) := by
    have := (le_div_iff₀ hX).mp hm1.1
    linarith
  have hxhi : (xy.1 : ℝ) ≤ X := by
    have := (div_le_iff₀ hX).mp hm1.2
    linarith
  have hylo : (0 : ℝ) ≤ (xy.2 : ℝ) := by
    have := (le_div_iff₀ hX).mp hm2.1
    linarith
  have hyhi : (xy.2 : ℝ) ≤ 2 * X := by
    have := (div_le_iff₀ hX).mp hm2.2
    linarith
  exact ⟨⟨by exact_mod_cast hxlo, Int.le_ceil_iff.mpr (by linarith)⟩,
    ⟨by exact_mod_cast hylo, Int.le_ceil_iff.mpr (by linarith)⟩⟩

private theorem norm_Rhat_fu_narrow_ge {f : Sec5b.BinaryQuadForm} {T X L β : ℝ}
    (hT : 0 < T) (hX : 0 < X) (hL : 1 ≤ L) (hXL : 40000 * L ≤ X)
    (hA0 : 0 ≤ (f.A : ℝ)) (hA : (f.A : ℝ) ≤ 25 * T)
    (hB0 : 0 ≤ (f.B : ℝ)) (hB : (f.B : ℝ) ≤ 15 * T)
    (hC0 : 0 ≤ (f.C : ℝ)) (hC : (f.C : ℝ) ≤ 15 * T)
    (hβ : β = L / (T * X ^ 2)) :
    X ^ 2 / 128 ≤ ‖Rhat_fu f (narrowWeight L hL) X 2 β‖ := by
  set Υ := narrowWeight L hL
  set φ₀ : ℝ := β * evalReal f (3 / 2 * X) (3 / 2 * X)
  set a : ℝ := X / 2 * (3 / 2 - rho L / 2)
  set b : ℝ := X / 2 * (3 / 2 + rho L / 2)
  set I : Finset ℤ := Finset.Icc ⌈a⌉ ⌊b⌋
  set A : Finset (ℤ × ℤ) := I ×ˢ (I.image (fun j => 2 * j))
  let g : ℤ × ℤ → ℂ := fun xy =>
    if ((2 : ℕ) : ℤ) ∣ 2 * xy.1 ∧ ((2 : ℕ) : ℤ) ∣ xy.2 then
      ((Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) : ℝ) : ℂ) *
        eChar (β * (f.eval (2 * xy.1) xy.2 : ℝ))
    else 0
  let S : Finset (ℤ × ℤ) := (Finset.Icc (0 : ℤ) ⌈X⌉ ×ˢ Finset.Icc (0 : ℤ) ⌈2 * X⌉) ∪ A
  have hsupp : Function.support g ⊆ (S : Set (ℤ × ℤ)) := fun xy hxy =>
    Finset.mem_coe.mpr (Finset.mem_union_left A (Rhat_fu_support_subset f Υ hX 2 β hxy))
  have hR : Rhat_fu f Υ X 2 β = ∑ xy ∈ S, g xy := by
    unfold Rhat_fu
    exact finsum_eq_sum_of_support_subset g hsupp
  have hre_pt : ∀ xy : ℤ × ℤ, ((2 : ℕ) : ℤ) ∣ 2 * xy.1 → ((2 : ℕ) : ℤ) ∣ xy.2 →
      Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) ≠ 0 →
      (1 / 2 : ℝ) ≤ (eChar (-φ₀) * eChar (β * (f.eval (2 * xy.1) xy.2 : ℝ))).re := by
    intro xy _ _ hne
    have h1 := narrowWeight_mem_Icc_of_ne_zero hL (left_ne_zero_of_mul hne)
    have h2 := narrowWeight_mem_Icc_of_ne_zero hL (right_ne_zero_of_mul hne)
    have hev : (f.eval (2 * xy.1) xy.2 : ℝ) =
        evalReal f (2 * (xy.1 : ℝ) / X * X) ((xy.2 : ℝ) / X * X) := by
      rw [div_mul_cancel₀ _ (ne_of_gt hX), div_mul_cancel₀ _ (ne_of_gt hX)]
      unfold evalReal Sec5b.BinaryQuadForm.eval
      push_cast
      ring
    rw [hev]
    exact eChar_rotated_re_ge_half hT hX hL hA0 hA hB0 hB hC0 hC hβ h1 h2
  have hterm_nonneg : ∀ xy : ℤ × ℤ, 0 ≤ (eChar (-φ₀) * g xy).re := by
    intro xy
    dsimp only [g]
    split_ifs with hd
    · rw [show eChar (-φ₀) * (((Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) : ℝ) : ℂ) *
            eChar (β * (f.eval (2 * xy.1) xy.2 : ℝ))) =
          ((Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) : ℝ) : ℂ) *
            (eChar (-φ₀) * eChar (β * (f.eval (2 * xy.1) xy.2 : ℝ))) by ring]
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      by_cases hw : Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) = 0
      · rw [hw, zero_mul]
      · exact mul_nonneg (mul_nonneg (Υ.nonneg _) (Υ.nonneg _))
          (le_trans (by norm_num) (hre_pt xy hd.1 hd.2 hw))
    · simp
  have hterm_ge : ∀ xy : ℤ × ℤ,
      (1 / 2 : ℝ) * (if ((2 : ℕ) : ℤ) ∣ 2 * xy.1 ∧ ((2 : ℕ) : ℤ) ∣ xy.2 then
        Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) else 0) ≤ (eChar (-φ₀) * g xy).re := by
    intro xy
    dsimp only [g]
    split_ifs with hd
    · rw [show eChar (-φ₀) * (((Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) : ℝ) : ℂ) *
            eChar (β * (f.eval (2 * xy.1) xy.2 : ℝ))) =
          ((Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) : ℝ) : ℂ) *
            (eChar (-φ₀) * eChar (β * (f.eval (2 * xy.1) xy.2 : ℝ))) by ring]
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      by_cases hw : Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) = 0
      · rw [hw, mul_zero, zero_mul]
      · rw [mul_comm (1 / 2 : ℝ)]
        exact mul_le_mul_of_nonneg_left (hre_pt xy hd.1 hd.2 hw)
          (mul_nonneg (Υ.nonneg _) (Υ.nonneg _))
    · simp
  set bL : ℝ := (∫ y : ℝ, narrowBump L hL y)⁻¹
  have hbL_ge : 1 / (2 * rho L) ≤ bL := inv_integral_narrowBump_ge hL
  have hI_mem : ∀ x ∈ I, Υ (2 * (x : ℝ) / X) = bL := by
    intro x hx
    rw [Finset.mem_Icc] at hx
    have hlo : a ≤ (x : ℝ) := le_trans (Int.le_ceil a) (by exact_mod_cast hx.1)
    have hhi : (x : ℝ) ≤ b := le_trans (by exact_mod_cast hx.2) (Int.floor_le b)
    apply narrowWeight_eq_const_on_plateau hL
    · rw [le_div_iff₀ hX]; dsimp only [a] at hlo; linarith
    · rw [div_le_iff₀ hX]; dsimp only [b] at hhi; linarith
  have hA_sum : ∑ xy ∈ A,
      (if ((2 : ℕ) : ℤ) ∣ 2 * xy.1 ∧ ((2 : ℕ) : ℤ) ∣ xy.2 then
        Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) else 0) =
      ((I.card : ℝ) ^ 2) * bL ^ 2 := by
    rw [Finset.sum_product]
    have hinner : ∀ x ∈ I,
        ∑ y ∈ I.image (fun j => 2 * j),
          (if ((2 : ℕ) : ℤ) ∣ 2 * x ∧ ((2 : ℕ) : ℤ) ∣ y then
            Υ (2 * (x : ℝ) / X) * Υ ((y : ℝ) / X) else 0) = (I.card : ℝ) * bL ^ 2 := by
      intro x hx
      rw [Finset.sum_image (fun j₁ _ j₂ _ h => by omega)]
      have heq : ∀ j ∈ I,
          (if ((2 : ℕ) : ℤ) ∣ 2 * x ∧ ((2 : ℕ) : ℤ) ∣ 2 * j then
            Υ (2 * (x : ℝ) / X) * Υ (((2 * j : ℤ) : ℝ) / X) else 0) = bL ^ 2 := by
        intro j hj
        have hd : ((2 : ℕ) : ℤ) ∣ 2 * x ∧ ((2 : ℕ) : ℤ) ∣ 2 * j := ⟨⟨x, by ring⟩, ⟨j, by ring⟩⟩
        simp only [hd, and_self, ↓reduceIte, Int.cast_mul, Int.cast_ofNat]
        rw [hI_mem x hx, hI_mem j hj, sq]
      rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
    ring
  have hXrho : 4 ≤ X * rho L := by
    unfold rho
    rw [mul_one_div, le_div_iff₀ (by positivity)]
    linarith
  have hba : b - a = X * rho L / 2 := by dsimp only [a, b]; ring
  have hI_card : X * rho L / 4 ≤ (I.card : ℝ) := by
    have hceil : (⌈a⌉ : ℝ) < a + 1 := Int.ceil_lt_add_one a
    have hfloor : b - 1 < (⌊b⌋ : ℝ) := Int.sub_one_lt_floor b
    have hle_ab : ⌈a⌉ ≤ ⌊b⌋ := by
      have : (⌈a⌉ : ℝ) < (⌊b⌋ : ℝ) := by linarith
      exact_mod_cast le_of_lt this
    have hcard_eq : (I.card : ℝ) = ((⌊b⌋ : ℝ) + 1 - (⌈a⌉ : ℝ)) := by
      rw [Int.card_Icc]
      have hnonneg : (0 : ℤ) ≤ ⌊b⌋ + 1 - ⌈a⌉ := by omega
      have hcast : ((⌊b⌋ + 1 - ⌈a⌉).toNat : ℤ) = ⌊b⌋ + 1 - ⌈a⌉ := Int.toNat_of_nonneg hnonneg
      exact_mod_cast hcast
    rw [hcard_eq]
    linarith
  have hprod_ge : X / 8 ≤ (I.card : ℝ) * bL := by
    have hr_pos : 0 < rho L := rho_pos hL
    have hmul : (X * rho L / 4) * (1 / (2 * rho L)) ≤ (I.card : ℝ) * bL :=
      mul_le_mul hI_card hbL_ge (by positivity) (by positivity)
    have hsimp : (X * rho L / 4) * (1 / (2 * rho L)) = X / 8 := by
      field_simp
      ring
    linarith
  have hsq_ge : X ^ 2 / 64 ≤ ((I.card : ℝ) ^ 2) * bL ^ 2 := by
    have hsq : (X / 8) ^ 2 ≤ ((I.card : ℝ) * bL) ^ 2 := by nlinarith
    linarith
  calc X ^ 2 / 128
      ≤ (1 / 2 : ℝ) * (((I.card : ℝ) ^ 2) * bL ^ 2) := by linarith
    _ = (1 / 2 : ℝ) * ∑ xy ∈ A,
          (if ((2 : ℕ) : ℤ) ∣ 2 * xy.1 ∧ ((2 : ℕ) : ℤ) ∣ xy.2 then
            Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) else 0) := by rw [hA_sum]
    _ = ∑ xy ∈ A, (1 / 2 : ℝ) *
          (if ((2 : ℕ) : ℤ) ∣ 2 * xy.1 ∧ ((2 : ℕ) : ℤ) ∣ xy.2 then
            Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) else 0) := by rw [Finset.mul_sum]
    _ ≤ ∑ xy ∈ A, (eChar (-φ₀) * g xy).re := Finset.sum_le_sum fun xy _ => hterm_ge xy
    _ ≤ ∑ xy ∈ S, (eChar (-φ₀) * g xy).re :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right fun xy _ _ =>
            hterm_nonneg xy
    _ = (∑ xy ∈ S, eChar (-φ₀) * g xy).re := by rw [Complex.re_sum]
    _ = (eChar (-φ₀) * Rhat_fu f Υ X 2 β).re := by rw [← Finset.mul_sum, ← hR]
    _ ≤ ‖eChar (-φ₀) * Rhat_fu f Υ X 2 β‖ := Complex.re_le_norm _
    _ = ‖Rhat_fu f Υ X 2 β‖ := by rw [norm_mul, norm_eChar, one_mul]

private theorem norm_Jf_narrow_ge {f : Sec5b.BinaryQuadForm} {T X L β : ℝ}
    (hT : 0 < T) (hX : 0 < X) (hL : 1 ≤ L)
    (hA0 : 0 ≤ (f.A : ℝ)) (hA : (f.A : ℝ) ≤ 25 * T)
    (hB0 : 0 ≤ (f.B : ℝ)) (hB : (f.B : ℝ) ≤ 15 * T)
    (hC0 : 0 ≤ (f.C : ℝ)) (hC : (f.C : ℝ) ≤ 15 * T)
    (hβ : β = L / (T * X ^ 2)) :
    X ^ 2 / 2 ≤ ‖Jf f (narrowWeight L hL) X β 0 0‖ := by
  set Υ := narrowWeight L hL
  set φ₀ : ℝ := β * evalReal f (3 / 2 * X) (3 / 2 * X)
  let g : ℝ × ℝ → ℂ := fun p =>
    ((Υ (p.1 / X) * Υ (p.2 / X) : ℝ) : ℂ) * (eChar (-φ₀) * eChar (β * evalReal f p.1 p.2))
  let h : ℝ × ℝ → ℝ := fun p => (1 / 2 : ℝ) * (Υ (p.1 / X) * Υ (p.2 / X))
  have hΥ_cont : Continuous (fun x : ℝ => Υ x) := Υ.contDiff.continuous
  have hg_cont : Continuous g := by
    dsimp only [g, eChar, evalReal]
    fun_prop
  have hh_cont : Continuous h := by
    dsimp only [h]
    fun_prop
  set K : Set (ℝ × ℝ) := Set.Icc X (2 * X) ×ˢ Set.Icc X (2 * X)
  have hK_compact : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hsupp_w : ∀ p : ℝ × ℝ, Υ (p.1 / X) * Υ (p.2 / X) ≠ 0 → p ∈ K := by
    intro p hp
    have h1 := Υ.tsupport_subset (subset_tsupport _ (Function.mem_support.mpr (left_ne_zero_of_mul hp)))
    have h2 := Υ.tsupport_subset (subset_tsupport _ (Function.mem_support.mpr (right_ne_zero_of_mul hp)))
    have h1lo := (le_div_iff₀ hX).mp h1.1
    have h1hi := (div_le_iff₀ hX).mp h1.2
    have h2lo := (le_div_iff₀ hX).mp h2.1
    have h2hi := (div_le_iff₀ hX).mp h2.2
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hg_supp : HasCompactSupport g := by
    refine HasCompactSupport.of_support_subset_isCompact hK_compact fun p hp => ?_
    rw [Function.mem_support] at hp
    apply hsupp_w
    intro h0
    apply hp
    dsimp only [g]
    rw [h0]
    simp
  have hh_supp : HasCompactSupport h := by
    refine HasCompactSupport.of_support_subset_isCompact hK_compact fun p hp => ?_
    rw [Function.mem_support] at hp
    apply hsupp_w
    intro h0
    apply hp
    dsimp only [h]
    rw [h0]
    simp
  have hg_int : MeasureTheory.Integrable g MeasureTheory.volume :=
    hg_cont.integrable_of_hasCompactSupport hg_supp
  have hh_int : MeasureTheory.Integrable h MeasureTheory.volume :=
    hh_cont.integrable_of_hasCompactSupport hh_supp
  have hgre_int : MeasureTheory.Integrable (fun p : ℝ × ℝ => (g p).re) MeasureTheory.volume :=
    hg_int.re
  have hrot : eChar (-φ₀) * Jf f Υ X β 0 0 = ∫ p : ℝ × ℝ, g p := by
    unfold Jf
    rw [← MeasureTheory.integral_const_mul]
    congr 1
    ext p
    simp only [g, zero_mul, sub_zero]
    ring
  have hre_eq : (eChar (-φ₀) * Jf f Υ X β 0 0).re = ∫ p : ℝ × ℝ, (g p).re := by
    rw [hrot]
    exact (Complex.reCLM.integral_comp_comm hg_int).symm
  have hpt : ∀ p : ℝ × ℝ, h p ≤ (g p).re := by
    intro p
    dsimp only [h, g]
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    by_cases hw : Υ (p.1 / X) * Υ (p.2 / X) = 0
    · rw [hw, mul_zero, zero_mul]
    · have h1 := narrowWeight_mem_Icc_of_ne_zero hL (left_ne_zero_of_mul hw)
      have h2 := narrowWeight_mem_Icc_of_ne_zero hL (right_ne_zero_of_mul hw)
      have hre := eChar_rotated_re_ge_half hT hX hL hA0 hA hB0 hB hC0 hC hβ h1 h2
      rw [div_mul_cancel₀ _ (ne_of_gt hX), div_mul_cancel₀ _ (ne_of_gt hX)] at hre
      rw [mul_comm (1 / 2 : ℝ)]
      exact mul_le_mul_of_nonneg_left hre (mul_nonneg (Υ.nonneg _) (Υ.nonneg _))
  have hh_eval : ∫ p : ℝ × ℝ, h p = X ^ 2 / 2 := by
    dsimp only [h]
    rw [MeasureTheory.integral_const_mul, MeasureTheory.Measure.volume_eq_prod,
      MeasureTheory.integral_prod_mul (fun x => Υ (x / X)) (fun y => Υ (y / X))]
    have hdiv : ∫ x : ℝ, Υ (x / X) = X := by
      rw [MeasureTheory.Measure.integral_comp_div (fun x => Υ x) X, abs_of_pos hX,
        smul_eq_mul, Υ.integral_eq_one, mul_one]
    rw [hdiv]
    ring
  calc X ^ 2 / 2
      = ∫ p : ℝ × ℝ, h p := hh_eval.symm
    _ ≤ ∫ p : ℝ × ℝ, (g p).re := MeasureTheory.integral_mono hh_int hgre_int hpt
    _ = (eChar (-φ₀) * Jf f Υ X β 0 0).re := hre_eq.symm
    _ ≤ ‖eChar (-φ₀) * Jf f Υ X β 0 0‖ := Complex.re_le_norm _
    _ = ‖Jf f Υ X β 0 0‖ := by rw [norm_mul, norm_eChar, one_mul]

end PhaseAndLowerBoundHelpers

/-! ### 5. Large-Scale Selection for Arbitrary `CircleParams` -/

section ScaleHelpers

private theorem exists_nat_rpow_gt {α : ℝ} (hα : 0 < α) (B : ℝ) :
    ∃ M : ℕ, ∀ N : ℕ, M ≤ N → B < (N : ℝ) ^ α := by
  let B' : ℝ := max B 1
  have hB' : 1 ≤ B' := le_max_right _ _
  have hB'_pos : 0 < B' := by linarith
  refine ⟨⌈B' ^ α⁻¹⌉₊ + 1, fun N hN => ?_⟩
  have hlt : B' ^ α⁻¹ < (N : ℝ) := by
    have h1 : B' ^ α⁻¹ ≤ (⌈B' ^ α⁻¹⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈B' ^ α⁻¹⌉₊ : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hpow : (B' ^ α⁻¹) ^ α < (N : ℝ) ^ α :=
    Real.rpow_lt_rpow (Real.rpow_nonneg (le_of_lt hB'_pos) _) hlt hα
  rw [← Real.rpow_mul (le_of_lt hB'_pos), inv_mul_cancel₀ (ne_of_gt hα), Real.rpow_one] at hpow
  exact lt_of_le_of_lt (le_max_left B 1) hpow

private theorem exists_large_scale (P : CircleParams) (N₀ : ℕ) (L : ℝ) :
    ∃ N : ℕ, N₀ ≤ N ∧
      1000 < P.T₁ N ∧
      1000 < P.T₂ N ∧
      (2 : ℝ) < P.U N ∧
      (1 : ℝ) < P.Q₀ N ∧
      40000 * L < paramX N := by
  have hα1 : 0 < 1 / (100 * (1 + P.C)) := by have := P.C_pos; positivity
  have hα2 : 0 < P.C / (100 * (1 + P.C)) := by have := P.C_pos; positivity
  have hαQ : 0 < (delta - P.Θ₁) / 2000 := by have := P.Θ₁_lt_delta; linarith
  have hαU : 0 < (delta - P.Θ₁) * P.η₀ ^ 2 / 200000 := by
    have := P.Θ₁_lt_delta; have := P.η₀_pos; positivity
  have hαX : (0 : ℝ) < 99 / 200 := by norm_num
  obtain ⟨M1, hM1⟩ := exists_nat_rpow_gt hα1 1000
  obtain ⟨M2, hM2⟩ := exists_nat_rpow_gt hα2 1000
  obtain ⟨MQ, hMQ⟩ := exists_nat_rpow_gt hαQ 1
  obtain ⟨MU, hMU⟩ := exists_nat_rpow_gt hαU 2
  obtain ⟨MX, hMX⟩ := exists_nat_rpow_gt hαX (40000 * L)
  let N : ℕ := max N₀ (max M1 (max M2 (max MQ (max MU MX))))
  have hN0 : N₀ ≤ N := le_max_left _ _
  have hN1 : M1 ≤ N := le_trans (le_max_left _ _) (le_max_right _ _)
  have hN2 : M2 ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hNQ : MQ ≤ N := le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hNU : MU ≤ N := le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _))))
  have hNX : MX ≤ N := le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _))))
  have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  refine ⟨N, hN0, ?_, ?_, ?_, ?_, ?_⟩
  · have hEq : P.T₁ N = (N : ℝ) ^ (1 / (100 * (1 + P.C))) := by
      unfold CircleParams.T₁ paramT
      rw [← Real.rpow_mul hN_nonneg]
      have hC1 : 1 + P.C ≠ 0 := by linarith [P.C_pos]
      congr 1; field_simp
    rw [hEq]; exact hM1 N hN1
  · have hEq : P.T₂ N = (N : ℝ) ^ (P.C / (100 * (1 + P.C))) := by
      unfold CircleParams.T₂ CircleParams.T₁ paramT
      rw [← Real.rpow_mul hN_nonneg, ← Real.rpow_mul hN_nonneg]
      have hC1 : 1 + P.C ≠ 0 := by linarith [P.C_pos]
      congr 1; field_simp
    rw [hEq]; exact hM2 N hN2
  · have hEq : P.U N = (N : ℝ) ^ ((delta - P.Θ₁) * P.η₀ ^ 2 / 200000) := by
      unfold CircleParams.U CircleParams.Q₀ paramT
      rw [← Real.rpow_mul hN_nonneg, ← Real.rpow_mul hN_nonneg]
      congr 1; ring
    rw [hEq]; exact hMU N hNU
  · have hEq : P.Q₀ N = (N : ℝ) ^ ((delta - P.Θ₁) / 2000) := by
      unfold CircleParams.Q₀ paramT
      rw [← Real.rpow_mul hN_nonneg]
      congr 1; ring
    rw [hEq]; exact hMQ N hNQ
  · exact hMX N hNX

end ScaleHelpers

/-! ### 6. Outright Refutations (Zero `sorry`, Standard Axioms Only) -/

/-- Paper: §7, Proposition 7.2, eq. (7.6), p. 42, with §1.4, p. 4 (REFUTATION — PROVED OUTRIGHT,
errata `E-701`). For EVERY `P : CircleParams`, the §1.4 uniform-in-`Υ` reading of (7.6) fails on
`fig1Root` with `(A^n, B^m)`, `q = 1`, `r = 0`, `u = 2`, `β = L / N`, and `narrowWeight L`, where
`‖Rhat_fu ...‖ ≥ X^2 / 128` while the RHS is `(2 C / L) X^2`, forcing `L ≤ 256 C`. -/
theorem Printed.prop_7_2_false (P : CircleParams) : ¬ Printed.prop_7_2 P := by
  intro h
  rcases h fig1Root fig1Root_isPrimitiveRootQuadruple with ⟨C, hC, hΥ⟩
  let L : ℝ := max 1 (256 * C + 1)
  have hL : 1 ≤ L := le_max_left _ _
  have hL_pos : 0 < L := by linarith
  have hL_gt : 256 * C < L := by linarith [le_max_right (1 : ℝ) (256 * C + 1)]
  rcases hΥ (narrowWeight L hL) with ⟨N₀, _, hN⟩
  rcases exists_large_scale P N₀ L with ⟨N, hN₀, hT1, hT2, hU, hQ0, hX_gt⟩
  obtain ⟨hp, hA0, hA, hB0, hB, hC0, hC_bd, _⟩ := pair_mem_familyPairs_and_bounds P hT1 hT2
  set n : ℕ := ⌊Real.sqrt (3 * P.T₁ N / 16)⌋₊
  set m : ℕ := ⌊Real.sqrt (3 * P.T₂ N / 16)⌋₊
  set p : Gamma × Gamma := (genA ^ n, genB ^ m)
  have hX_pos : 0 < paramX N := by linarith
  have hT_pos : 0 < paramT N := by
    rw [← P.T₁_mul_T₂ (Nat.cast_nonneg N)]
    positivity
  have hN_eq : paramT N * paramX N ^ 2 = (N : ℝ) := paramT_mul_paramX_sq (Nat.cast_nonneg N)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by rw [← hN_eq]; positivity
  set β : ℝ := L / (N : ℝ)
  have hβ_pos : 0 < β := div_pos hL_pos hN_pos
  have hβ_eq : β = L / (paramT N * paramX N ^ 2) := by rw [hN_eq]
  have hβ_lt : |β| < 1 / (((1 : ℕ) : ℝ) * paramM N) := by
    rw [abs_of_pos hβ_pos, hβ_eq, Nat.cast_one, one_mul]
    unfold paramM
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hbound := hN N hN₀ p hp 2 1 0 (by decide) ⟨1, rfl⟩ (by simpa using hU)
    le_rfl (by simpa using hQ0) (by decide) (by decide) β (ne_of_gt hβ_pos) hβ_lt
  have hθ : ((0 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) + β = β := by simp
  rw [hθ] at hbound
  have hlow : paramX N ^ 2 / 128 ≤
      ‖Rhat_fu (Sec5b.tag fig1Root p).form (narrowWeight L hL) (paramX N) 2 β‖ :=
    norm_Rhat_fu_narrow_ge hT_pos hX_pos hL (le_of_lt hX_gt) hA0 hA hB0 hB hC0 hC_bd hβ_eq
  have hrhs : C * ((2 : ℕ) : ℝ) * (Real.sqrt ((1 : ℕ) : ℝ) * |β| * paramT N)⁻¹ =
      2 * C / L * paramX N ^ 2 := by
    rw [abs_of_pos hβ_pos, hβ_eq, Nat.cast_one, Nat.cast_ofNat, Real.sqrt_one, one_mul]
    field_simp
  rw [hrhs] at hbound
  have hle : paramX N ^ 2 / 128 ≤ 2 * C / L * paramX N ^ 2 := le_trans hlow hbound
  have hcancel : 1 / 128 ≤ 2 * C / L := by nlinarith [sq_pos_of_pos hX_pos]
  have hcontra : L ≤ 256 * C := by
    have := (le_div_iff₀ hL_pos).mp hcancel
    linarith
  linarith

/-- Paper: §7, eq. (7.8), p. 42, with §1.4, p. 4 (REFUTATION — PROVED OUTRIGHT, errata `E-701`).
For EVERY `P : CircleParams`, the §1.4 uniform-in-`Υ` reading of stationary phase (7.8) (with any
gasket-dependent cutoff `D > 0`) fails on `fig1Root` with `(A^n, B^m)`, `q = 1`, `r = 0`, `u = 2`,
`β = L / N`, `(n, m) = (0, 0)`, and `narrowWeight L`, where `‖Jf ... 0 0‖ ≥ X^2 / 2` while
`H ≤ 1 / (|β| √|disc|) ≤ X^2 / (2 L)`, forcing `L ≤ C`. -/
theorem Printed.eq_7_8_false (P : CircleParams) : ¬ Printed.eq_7_8 P := by
  intro h
  rcases h fig1Root fig1Root_isPrimitiveRootQuadruple with ⟨D, C, hD, hC, hΥ⟩
  let L : ℝ := max 1 (C + 1)
  have hL : 1 ≤ L := le_max_left _ _
  have hL_pos : 0 < L := by linarith
  have hL_gt : C < L := by linarith [le_max_right (1 : ℝ) (C + 1)]
  rcases hΥ (narrowWeight L hL) with ⟨N₀, _, hN⟩
  rcases exists_large_scale P N₀ L with ⟨N, hN₀, hT1, hT2, hU, hQ0, hX_gt⟩
  obtain ⟨hp, hA0, hA, hB0, hB, hC0, hC_bd, hdisc_ge⟩ := pair_mem_familyPairs_and_bounds P hT1 hT2
  set n : ℕ := ⌊Real.sqrt (3 * P.T₁ N / 16)⌋₊
  set m : ℕ := ⌊Real.sqrt (3 * P.T₂ N / 16)⌋₊
  set p : Gamma × Gamma := (genA ^ n, genB ^ m)
  have hX_pos : 0 < paramX N := by linarith
  have hT_pos : 0 < paramT N := by
    rw [← P.T₁_mul_T₂ (Nat.cast_nonneg N)]
    positivity
  have hN_eq : paramT N * paramX N ^ 2 = (N : ℝ) := paramT_mul_paramX_sq (Nat.cast_nonneg N)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by rw [← hN_eq]; positivity
  set β : ℝ := L / (N : ℝ)
  have hβ_pos : 0 < β := div_pos hL_pos hN_pos
  have hβ_eq : β = L / (paramT N * paramX N ^ 2) := by rw [hN_eq]
  have hβ_lt : |β| < 1 / (((1 : ℕ) : ℝ) * paramM N) := by
    rw [abs_of_pos hβ_pos, hβ_eq, Nat.cast_one, one_mul]
    unfold paramM
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hnm : max |((0 : ℤ) : ℝ)| |((0 : ℤ) : ℝ)| ≤
      D * |β| * paramT N * paramX N * (((2 : ℕ) : ℝ) * (q0Val 1 2 : ℝ)) := by
    have hq0 : q0Val 1 2 = 1 := by decide
    rw [hq0]
    simp only [Int.cast_zero, abs_zero, max_self, Nat.cast_one, Nat.cast_ofNat, mul_one]
    positivity
  have hbound := (hN N hN₀ p hp 2 1 0 (by decide) ⟨1, rfl⟩ (by simpa using hU)
    le_rfl (by simpa using hQ0) (by decide) (by decide) β (ne_of_gt hβ_pos) hβ_lt 0 0 hnm).1
  simp only [Int.cast_zero, zero_div] at hbound
  have hlow : paramX N ^ 2 / 2 ≤
      ‖Jf (Sec5b.tag fig1Root p).form (narrowWeight L hL) (paramX N) β 0 0‖ :=
    norm_Jf_narrow_ge hT_pos hX_pos hL hA0 hA hB0 hB hC0 hC_bd hβ_eq
  have hH_le : min (paramX N ^ 2)
      (1 / (|β| * Real.sqrt |((Sec5b.tag fig1Root p).form.disc : ℝ)|)) ≤
      paramX N ^ 2 / (2 * L) := by
    refine le_trans (min_le_right _ _) ?_
    rw [abs_of_pos hβ_pos, hβ_eq]
    have hden : 2 * L / paramX N ^ 2 ≤
        L / (paramT N * paramX N ^ 2) * Real.sqrt |((Sec5b.tag fig1Root p).form.disc : ℝ)| := by
      have h1 : L / (paramT N * paramX N ^ 2) * (2 * paramT N) ≤
          L / (paramT N * paramX N ^ 2) * Real.sqrt |((Sec5b.tag fig1Root p).form.disc : ℝ)| :=
        mul_le_mul_of_nonneg_left hdisc_ge (by positivity)
      have h2 : L / (paramT N * paramX N ^ 2) * (2 * paramT N) = 2 * L / paramX N ^ 2 := by
        field_simp
      linarith
    have hinv : 1 / (L / (paramT N * paramX N ^ 2) *
          Real.sqrt |((Sec5b.tag fig1Root p).form.disc : ℝ)|) ≤
        1 / (2 * L / paramX N ^ 2) :=
      one_div_le_one_div_of_le (by positivity) hden
    have hsimp : 1 / (2 * L / paramX N ^ 2) = paramX N ^ 2 / (2 * L) := by
      field_simp
    linarith
  have hle : paramX N ^ 2 / 2 ≤ C * (paramX N ^ 2 / (2 * L)) :=
    le_trans hlow (le_trans hbound (mul_le_mul_of_nonneg_left hH_le (le_of_lt hC)))
  have hcancel : (1 : ℝ) ≤ C / L := by
    have hX2 : 0 < paramX N ^ 2 / 2 := by positivity
    have hmul : C * (paramX N ^ 2 / (2 * L)) = (C / L) * (paramX N ^ 2 / 2) := by ring
    rw [hmul] at hle
    nlinarith
  have hcontra : L ≤ C := by
    have := (le_div_iff₀ hL_pos).mp hcancel
    linarith
  linarith

end Apollonian.Sec7
