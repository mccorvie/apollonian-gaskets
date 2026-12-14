module

public import Apollonian.Sec9a
import Apollonian.Sec9_Imports
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import PaperLib.NumberTheory.Divisor.WigertBound

/-!
# Section 9 (Part b): Minor Arcs III — Main Bounds and Witnesses (`Apollonian.Sec9b`)

Bourgain–Kontorovich (with Appendix by Varjú), *On the local-global conjecture for integral
Apollonian gaskets*, §9, pp. 48–51 (eqs. (9.6)–(9.12), Lemma 9.1, Propositions 9.2–9.4,
Theorem 9.5):

1. Positive primitive null-cone compatibility for `swapCoord j v₀` (`isPosPrimNull_swapCoord`,
   `ofGamma_isValid_of_cone`, `occurs_valid_of_cone`) and uniform modular-sum bounds
   `SsumEff_bound_5_7` and `SsumEff_bound_5_9` derived from `Apollonian.Sec5b.lemma5_7` and
   `Apollonian.Sec5b.lemma5_9_gcd`.
2. Exact additive diagonal majorant partition `lemma9_1RHS_diag_eq_add` (eq. (9.9), p. 50;
   Deviation: E-904) and Lemma 9.1 (eq. (9.6), pp. 48–49) over `Sec5b.symBox (boxCutoff ε₀ P N Q)`
   with explicit additive tail `O(N^(-10))`, handling both even and odd $u$ (Deviation: E-901),
   together with its standard specialization `lemma9_1_std` at $\varepsilon_0 = 10^{-5}$.
3. Propositions 9.2 (eqs. (9.7)–(9.8), p. 49), 9.3 (eqs. (9.10)–(9.11), p. 50; Deviation: E-902),
   and 9.4 (eq. (9.12), p. 51; Deviation: E-902), all stated uniformly in $Q \in [X, M)$ with
   $\eta, C > 0$ quantified before the smooth weight $\Upsilon$, for any primitive positive
   null quadruple `v`.
4. Theorem 9.5 (p. 51), matching `Apollonian.Sec3.arcBounds`'s exact quantifier order and
   **proved directly** from Propositions 9.2, 9.3, and 9.4 (plus `theorem9_5_swapCoord`).
5. Joint non-vacuity and active-term witnesses (`SsumEff_nonzero_witness`,
   `lambdaF_nonzero_witness`, `joint_sec9_witness`, `active_terms`).

Re-exported together with `Apollonian.Sec9a` by `Apollonian.Sec9`.
-/

public section

namespace Apollonian.Sec9

/-! ### 1. Positive primitive null cone and modular bounds for `SsumEff` -/

section ConeHelpers

private theorem sumPos_S1 (v : Fin 4 → ℤ) (hF : descartesForm v = 0)
    (hs : 0 < v 0 + v 1 + v 2 + v 3) :
    0 < (S1.mulVec v) 0 + (S1.mulVec v) 1 + (S1.mulVec v) 2 + (S1.mulVec v) 3 := by
  simp only [descartesForm] at hF
  simp only [S1, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  nlinarith [sq_nonneg (v 1 - v 2), sq_nonneg (v 2 - v 3), sq_nonneg (v 1 - v 3),
    sq_nonneg (v 1 + v 2 + v 3)]

private theorem sumPos_S2 (v : Fin 4 → ℤ) (hF : descartesForm v = 0)
    (hs : 0 < v 0 + v 1 + v 2 + v 3) :
    0 < (S2.mulVec v) 0 + (S2.mulVec v) 1 + (S2.mulVec v) 2 + (S2.mulVec v) 3 := by
  simp only [descartesForm] at hF
  simp only [S2, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  nlinarith [sq_nonneg (v 0 - v 2), sq_nonneg (v 2 - v 3), sq_nonneg (v 0 - v 3),
    sq_nonneg (v 0 + v 2 + v 3)]

private theorem sumPos_S3 (v : Fin 4 → ℤ) (hF : descartesForm v = 0)
    (hs : 0 < v 0 + v 1 + v 2 + v 3) :
    0 < (S3.mulVec v) 0 + (S3.mulVec v) 1 + (S3.mulVec v) 2 + (S3.mulVec v) 3 := by
  simp only [descartesForm] at hF
  simp only [S3, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  nlinarith [sq_nonneg (v 0 - v 1), sq_nonneg (v 1 - v 3), sq_nonneg (v 0 - v 3),
    sq_nonneg (v 0 + v 1 + v 3)]

private theorem sumPos_S4 (v : Fin 4 → ℤ) (hF : descartesForm v = 0)
    (hs : 0 < v 0 + v 1 + v 2 + v 3) :
    0 < (S4.mulVec v) 0 + (S4.mulVec v) 1 + (S4.mulVec v) 2 + (S4.mulVec v) 3 := by
  simp only [descartesForm] at hF
  simp only [S4, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  nlinarith [sq_nonneg (v 0 - v 1), sq_nonneg (v 1 - v 2), sq_nonneg (v 0 - v 2),
    sq_nonneg (v 0 + v 1 + v 2)]

private theorem sumPos_of_mem {g : Matrix.GeneralLinearGroup (Fin 4) ℤ}
    (hg : g ∈ apollonianGroup) (v : Fin 4 → ℤ) (hF : descartesForm v = 0)
    (hs : 0 < v 0 + v 1 + v 2 + v 3) :
    0 < (g.val.mulVec v) 0 + (g.val.mulVec v) 1 + (g.val.mulVec v) 2 + (g.val.mulVec v) 3 := by
  induction hg using Subgroup.closure_induction generalizing v with
  | mem x hx =>
    rcases hx with rfl | rfl | rfl | rfl
    · exact sumPos_S1 v hF hs
    · exact sumPos_S2 v hF hs
    · exact sumPos_S3 v hF hs
    · exact sumPos_S4 v hF hs
  | one => simpa using hs
  | mul x y hx hy ihx ihy =>
    have hFy : descartesForm (y.val.mulVec v) = 0 := by
      rw [descartesForm_mulVec_of_mem_apollonianGroup hy, hF]
    simpa [Matrix.mulVec_mulVec] using ihx (y.val.mulVec v) hFy (ihy v hF hs)
  | inv x hx ihx =>
    have hFx : descartesForm (x⁻¹.val.mulVec v) = 0 := by
      rw [descartesForm_mulVec_of_mem_apollonianGroup (Subgroup.inv_mem _ hx), hF]
    have hinv : x.val.mulVec (x⁻¹.val.mulVec v) = v := by
      rw [Matrix.mulVec_mulVec]
      change (x * x⁻¹).val.mulVec v = v
      simp
    set w := x⁻¹.val.mulVec v
    have hne : w 0 + w 1 + w 2 + w 3 ≠ 0 := by
      intro h0
      have hvec0 : w = 0 := by
        simp only [descartesForm] at hFx
        have hsq : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 = 0 := by nlinarith
        have h00 : w 0 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2), sq_nonneg (w 3)]
        have h01 : w 1 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2), sq_nonneg (w 3)]
        have h02 : w 2 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2), sq_nonneg (w 3)]
        have h03 : w 3 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2), sq_nonneg (w 3)]
        ext i; fin_cases i <;> assumption
      have hv0 : v = 0 := by rw [← hinv, hvec0, Matrix.mulVec_zero]
      rw [hv0] at hs; simp at hs
    by_contra hle
    push Not at hle
    have hneg : 0 < (-w) 0 + (-w) 1 + (-w) 2 + (-w) 3 := by
      simp only [Pi.neg_apply]; omega
    have hFneg : descartesForm (-w) = 0 := by
      simp only [descartesForm, Pi.neg_apply] at hFx ⊢; linarith
    have hpos := ihx (-w) hFneg hneg
    rw [Matrix.mulVec_neg, hinv] at hpos
    simp only [Pi.neg_apply] at hpos
    omega

private theorem isPrimitiveQuadruple_mulVec (g : Matrix.GeneralLinearGroup (Fin 4) ℤ)
    {v : Fin 4 → ℤ} (hv : IsPrimitiveQuadruple v) : IsPrimitiveQuadruple (g.val.mulVec v) := by
  intro d hd
  apply hv d
  intro i
  have hv' : v = g⁻¹.val.mulVec (g.val.mulVec v) := by
    rw [Matrix.mulVec_mulVec]
    change v = (g⁻¹ * g).val.mulVec v
    simp
  rw [hv', Matrix.mulVec, dotProduct]
  exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (hd j) _

private theorem int_gcd_eq_of_dvd_sub {a b : ℤ} {k : ℕ} (h : (k : ℤ) ∣ (a - b)) :
    Int.gcd a k = Int.gcd b k := by
  apply Nat.dvd_antisymm
  · rw [Int.gcd, Int.gcd, Nat.dvd_gcd_iff]
    refine ⟨?_, Nat.gcd_dvd_right _ _⟩
    have hd1 : ((Int.gcd a k : ℕ) : ℤ) ∣ a := Int.gcd_dvd_left a k
    have hd2 : ((Int.gcd a k : ℕ) : ℤ) ∣ (k : ℤ) := Int.gcd_dvd_right a k
    have hsub : ((Int.gcd a k : ℕ) : ℤ) ∣ (a - b) := dvd_trans hd2 h
    have hb : ((Int.gcd a k : ℕ) : ℤ) ∣ b := by
      have : b = a - (a - b) := by ring
      rw [this]
      exact dvd_sub hd1 hsub
    exact Int.natCast_dvd.mp hb
  · rw [Int.gcd, Int.gcd, Nat.dvd_gcd_iff]
    refine ⟨?_, Nat.gcd_dvd_right _ _⟩
    have hd1 : ((Int.gcd b k : ℕ) : ℤ) ∣ b := Int.gcd_dvd_left b k
    have hd2 : ((Int.gcd b k : ℕ) : ℤ) ∣ (k : ℤ) := Int.gcd_dvd_right b k
    have hsub : ((Int.gcd b k : ℕ) : ℤ) ∣ (a - b) := dvd_trans hd2 h
    have ha : ((Int.gcd b k : ℕ) : ℤ) ∣ a := by
      have : a = b + (a - b) := by ring
      rw [this]
      exact dvd_add hd1 hsub
    exact Int.natCast_dvd.mp ha

private theorem int_gcd_two_mul_le {a b : ℤ} {k : ℕ} (hb : b ≠ 0) (h : (k : ℤ) ∣ (a - b)) :
    Int.gcd a (2 * k) ≤ 2 * b.natAbs := by
  have hdvd : Int.gcd a (2 * k) ∣ 2 * Int.gcd a k := by
    rw [Int.gcd, Int.gcd, ← Nat.gcd_mul_left]
    exact Nat.dvd_gcd (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) 2) (Nat.gcd_dvd_right _ _)
  have heq : Int.gcd a k = Int.gcd b k := int_gcd_eq_of_dvd_sub h
  have hbk_pos : 0 < Int.gcd b k := by
    rw [Int.gcd]
    exact Nat.gcd_pos_of_pos_left k (Int.natAbs_pos.mpr hb)
  have hle1 : Int.gcd a (2 * k) ≤ 2 * Int.gcd b k := by
    rw [← heq]
    exact Nat.le_of_dvd (by omega) hdvd
  have hle2 : Int.gcd b k ≤ b.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hb) (Nat.gcd_dvd_left _ _)
  omega

private theorem eval_shift_sub_dvd (f : Sec5b.BinaryQuadForm) (m n d : ℤ) :
    d ∣ (f.eval m (-(n + d)) - f.eval m (-n)) :=
  ⟨-2 * f.B * m + 2 * f.C * n + f.C * d, by unfold Sec5b.BinaryQuadForm.eval; ring⟩

end ConeHelpers

/-- Paper: §2.2, §3, p. 11 (settlement of `E-207`).
Every coordinate swap `swapCoord j v₀` of a primitive root quadruple `v₀` lies on the positive
primitive Descartes null cone (even for `j = 0`, where root ordering fails). -/
theorem isPosPrimNull_swapCoord (v₀ : Fin 4 → ℤ) (hv₀ : IsPrimitiveRootQuadruple v₀)
    (j : Fin 4) :
    descartesForm (Sec3.swapCoord j v₀) = 0 ∧
      IsPrimitiveQuadruple (Sec3.swapCoord j v₀) ∧
      0 < Sec3.swapCoord j v₀ 0 + Sec3.swapCoord j v₀ 1 +
          Sec3.swapCoord j v₀ 2 + Sec3.swapCoord j v₀ 3 := by
  obtain ⟨hF, hprim, -, -, -, -, -, hsum⟩ := hv₀
  refine ⟨?_, ?_, ?_⟩
  · rw [Sec3.descartesForm_swapCoord, hF]
  · intro d hd
    apply hprim d
    intro i
    have hi := hd (Equiv.swap j 3 i)
    simpa [Sec3.swapCoord] using hi
  · fin_cases j <;> simp [Sec3.swapCoord, Equiv.swap_apply_def] <;> linarith

/-- Paper: §2.2, eq. (2.16), p. 9; §5.2, p. 29 (cone generalization for `E-207`).
Every Apollonian shifted form `ShiftedQuadForm.ofGamma v γ` from a primitive positive null
quadruple `v` with `aGamma v γ > 0` satisfies `ShiftedQuadForm.IsValid`. -/
theorem ofGamma_isValid_of_cone (v : Fin 4 → ℤ)
    (hv : descartesForm v = 0 ∧ IsPrimitiveQuadruple v ∧ 0 < v 0 + v 1 + v 2 + v 3)
    (γ : Gamma) (ha : 0 < aGamma v γ) :
    (Sec5b.ShiftedQuadForm.ofGamma v γ).IsValid := by
  obtain ⟨hF₀, hprim₀, hs₀⟩ := hv
  have hdisc := discriminant_fGamma hF₀ γ
  have hB := two_mul_BGamma hF₀ γ
  have hγ : γ.val ∈ apollonianGroup := (mem_Gamma_iff.mp γ.property).1
  have hF : descartesForm (vGamma v γ) = 0 := by
    rw [vGamma, descartesForm_mulVec_of_mem_apollonianGroup hγ, hF₀]
  have hs : 0 < vGamma v γ 0 + vGamma v γ 1 + vGamma v γ 2 + vGamma v γ 3 :=
    sumPos_of_mem hγ v hF₀ hs₀
  have hprim : IsPrimitiveQuadruple (vGamma v γ) := isPrimitiveQuadruple_mulVec γ.val hprim₀
  have hdet : AGamma v γ * CGamma v γ - BGamma v γ ^ 2 = aGamma v γ ^ 2 := by linarith
  simp only [descartesForm] at hF
  unfold AGamma CGamma aGamma bGamma cGamma dGamma at *
  set a := vGamma v γ 0
  set b := vGamma v γ 1
  set c := vGamma v γ 2
  set d := vGamma v γ 3
  set B := BGamma v γ
  refine ⟨?_, ?_, ha, hdet⟩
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
    intro i; fin_cases i <;> assumption
  · show 0 < a + b
    by_contra hAn
    push Not at hAn
    have hAC : 0 < (a + b) * (a + d) := by nlinarith [sq_nonneg B]
    have hAn' : a + b < 0 := by
      rcases hAn.lt_or_eq with h | h
      · exact h
      · rw [h, zero_mul] at hAC; exact absurd hAC (lt_irrefl 0)
    have hCn : a + d < 0 := by by_contra hC; push Not at hC; nlinarith
    nlinarith [sq_nonneg (a - c), sq_nonneg (a + c)]

/-- Every pair occurring in `(3.3)` for a primitive positive null quadruple `v` yields a valid
shifted binary quadratic form. -/
theorem occurs_valid_of_cone {v : Fin 4 → ℤ} {D s : ℝ} {p : Gamma × Gamma}
    (hv : descartesForm v = 0 ∧ IsPrimitiveQuadruple v ∧ 0 < v 0 + v 1 + v 2 + v 3)
    (h : Sec5b.occurs v D s p) :
    (Sec5b.tag v p).IsValid := by
  have hs0 : 0 < s := lt_trans zero_lt_one h.1
  have ha : (0 : ℝ) < ((Sec5b.tag v p).shift : ℝ) :=
    lt_trans (by positivity) h.2.2.2
  exact ofGamma_isValid_of_cone v hv (p.1 * p.2) (Int.cast_pos.mp ha)

/-- Paper: §5.2, Lemma 5.7 (eq. (5.31), p. 31) lifted to `SsumEff` for both even and odd $u$
(used in Propositions 9.2 and 9.4, pp. 49, 51; Deviation: E-901). -/
theorem SsumEff_bound_5_7 :
    ∃ C : ℝ, 0 < C ∧
      ∀ (q u : ℕ), 1 ≤ q → 1 ≤ u →
      ∀ (frakF frakF' : Sec5b.ShiftedQuadForm), frakF.IsValid → frakF'.IsValid →
      ∀ (n m n' m' : ℤ),
        ‖SsumEff q u frakF frakF' n m n' m'‖ ≤
          C * ((q : ℝ) / (q0Val q u : ℝ)) ^ 2 *
            ((((Int.gcd (frakF.shift ^ 2) (q0Val q u : ℤ) : ℕ) : ℝ) *
              ((Int.gcd (frakF'.shift ^ 2) (q0Val q u : ℤ) : ℕ) : ℝ)) ^ (1 / 2 : ℝ) /
              (q : ℝ) ^ (5 / 4 : ℝ)) *
            ((Int.gcd (frakF.shift - frakF'.shift) (q : ℤ) : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
  obtain ⟨C, hC, h57⟩ := Sec5b.lemma5_7
  refine ⟨C, hC, fun q u hq _ frakF frakF' hF hF' n m n' m' => ?_⟩
  have hq0 : 1 ≤ q0Val q u := q0Val_pos hq
  have hdvd : q0Val q u ∣ q := q0Val_dvd q u hq
  have hcop : Int.gcd (u0Val q u : ℤ) (q0Val q u) = 1 := by
    simpa [Int.gcd, Nat.Coprime] using coprime_u0Val_q0Val (u := u) hq
  by_cases he : Even u
  · simp only [SsumEff, he, ↓reduceIte]
    exact h57 q (q0Val q u) hq0 hq hdvd frakF frakF' hF hF' n m n' m' (u0Val q u : ℤ) hcop
  · by_cases ho : Odd (q0Val q u)
    · simp only [SsumEff, he, ho, ↓reduceIte]
      have hcop4 : Int.gcd (4 * (u0Val q u : ℤ)) (q0Val q u) = 1 := by
        have h2 : Nat.Coprime 2 (q0Val q u) := Nat.Coprime.symm ho.coprime_two_right
        have h4 : Nat.Coprime 4 (q0Val q u) := by
          have := h2.pow_left 2
          norm_num at this
          exact this
        have hmul : Nat.Coprime (4 * u0Val q u) (q0Val q u) :=
          h4.mul_left (coprime_u0Val_q0Val hq)
        have hcast : (4 * (u0Val q u : ℤ)).natAbs = 4 * u0Val q u := by
          exact_mod_cast Int.natAbs_natCast (4 * u0Val q u)
        rw [Int.gcd, hcast]
        exact hmul
      exact h57 q (q0Val q u) hq0 hq hdvd frakF frakF' hF hF'
        n (2 * m) n' (2 * m') (4 * (u0Val q u : ℤ)) hcop4
    · simp only [SsumEff, he, ho, ↓reduceIte]
      set B :=
        C * ((q : ℝ) / (q0Val q u : ℝ)) ^ 2 *
          ((((Int.gcd (frakF.shift ^ 2) (q0Val q u : ℤ) : ℕ) : ℝ) *
            ((Int.gcd (frakF'.shift ^ 2) (q0Val q u : ℤ) : ℕ) : ℝ)) ^ (1 / 2 : ℝ) /
            (q : ℝ) ^ (5 / 4 : ℝ)) *
          ((Int.gcd (frakF.shift - frakF'.shift) (q : ℤ) : ℕ) : ℝ) ^ (1 / 4 : ℝ)
      have hb1 := h57 q (q0Val q u) hq0 hq hdvd frakF frakF' hF hF'
        n m n' m' (u0Val q u : ℤ) hcop
      have hb2 := h57 q (q0Val q u) hq0 hq hdvd frakF frakF' hF hF'
        (n + ((q0Val q u / 2 : ℕ) : ℤ)) m n' m' (u0Val q u : ℤ) hcop
      have hb3 := h57 q (q0Val q u) hq0 hq hdvd frakF frakF' hF hF'
        n m (n' + ((q0Val q u / 2 : ℕ) : ℤ)) m' (u0Val q u : ℤ) hcop
      have hb4 := h57 q (q0Val q u) hq0 hq hdvd frakF frakF' hF hF'
        (n + ((q0Val q u / 2 : ℕ) : ℤ)) m (n' + ((q0Val q u / 2 : ℕ) : ℤ)) m'
        (u0Val q u : ℤ) hcop
      have hnorm4 : ‖(1 : ℂ) / 4‖ = (1 : ℝ) / 4 := by norm_num
      rw [norm_mul, hnorm4]
      have htri := norm_add_le
        (Sec5b.Ssum q (q0Val q u) frakF frakF' n m n' m' (u0Val q u : ℤ) +
         Sec5b.Ssum q (q0Val q u) frakF frakF' (n + ((q0Val q u / 2 : ℕ) : ℤ)) m n' m'
           (u0Val q u : ℤ) +
         Sec5b.Ssum q (q0Val q u) frakF frakF' n m (n' + ((q0Val q u / 2 : ℕ) : ℤ)) m'
           (u0Val q u : ℤ))
        (Sec5b.Ssum q (q0Val q u) frakF frakF' (n + ((q0Val q u / 2 : ℕ) : ℤ)) m
          (n' + ((q0Val q u / 2 : ℕ) : ℤ)) m' (u0Val q u : ℤ))
      have htri2 := norm_add_le
        (Sec5b.Ssum q (q0Val q u) frakF frakF' n m n' m' (u0Val q u : ℤ) +
         Sec5b.Ssum q (q0Val q u) frakF frakF' (n + ((q0Val q u / 2 : ℕ) : ℤ)) m n' m'
           (u0Val q u : ℤ))
        (Sec5b.Ssum q (q0Val q u) frakF frakF' n m (n' + ((q0Val q u / 2 : ℕ) : ℤ)) m'
           (u0Val q u : ℤ))
      have htri3 := norm_add_le
        (Sec5b.Ssum q (q0Val q u) frakF frakF' n m n' m' (u0Val q u : ℤ))
        (Sec5b.Ssum q (q0Val q u) frakF frakF' (n + ((q0Val q u / 2 : ℕ) : ℤ)) m n' m'
           (u0Val q u : ℤ))
      linarith

/-- Paper: §5.2, Lemma 5.9 (eq. (5.33), p. 32) lifted to `SsumEff` for both even and odd $u$
(used in Proposition 9.3, p. 50; uses `Apollonian.Sec5b.lemma5_9_gcd` to handle odd $u$ at
even $q_0$ without losing cancellation under the $q_0/2$ shift; Deviation: E-901). -/
theorem SsumEff_bound_5_9 :
    ∃ C : ℝ, 0 < C ∧
      ∀ (q u : ℕ), 1 ≤ q → 1 ≤ u →
      ∀ (frakF frakF' : Sec5b.ShiftedQuadForm), frakF.IsValid → frakF'.IsValid →
        frakF.shift = frakF'.shift →
      ∀ (n m n' m' : ℤ),
        frakF.form.eval (effM u (q0Val q u) m) (-n) ≠
          frakF'.form.eval (effM u (q0Val q u) m') (-n') →
        ‖SsumEff q u frakF frakF' n m n' m'‖ ≤
          C * ((q : ℝ) / (q0Val q u : ℝ)) ^ 5 *
            (((Int.gcd (frakF.shift ^ 2) (q0Val q u : ℤ) : ℕ) : ℝ) / (q : ℝ) ^ (9 / 8 : ℝ)) *
            (|((frakF.form.eval (effM u (q0Val q u) m) (-n) -
                frakF'.form.eval (effM u (q0Val q u) m') (-n') : ℤ) : ℝ)|) ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC, h59⟩ := Sec5b.lemma5_9_gcd
  refine ⟨Real.sqrt 2 * C, by positivity,
    fun q u hq _ frakF frakF' hF hF' ha n m n' m' hne => ?_⟩
  have hq0 : 1 ≤ q0Val q u := q0Val_pos hq
  have hdvd : q0Val q u ∣ q := q0Val_dvd q u hq
  have hcop : Int.gcd (u0Val q u : ℤ) (q0Val q u) = 1 := by
    simpa [Int.gcd, Nat.Coprime] using coprime_u0Val_q0Val (u := u) hq
  have hsqrt_ge_one : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  set Ffac : ℝ :=
    ((q : ℝ) / (q0Val q u : ℝ)) ^ 5 *
      (((Int.gcd (frakF.shift ^ 2) (q0Val q u : ℤ) : ℕ) : ℝ) / (q : ℝ) ^ (9 / 8 : ℝ))
  have hFfac_nonneg : 0 ≤ Ffac := by positivity
  by_cases he : Even u
  · have hno : ¬ Odd u := Nat.not_odd_iff_even.mpr he
    simp only [SsumEff, effM, he, hno, false_and, ↓reduceIte]
    set Δ : ℤ := frakF.form.eval m (-n) - frakF'.form.eval m' (-n')
    have hΔ : Δ ≠ 0 := by
      simp only [effM, hno, false_and, ↓reduceIte] at hne
      exact sub_ne_zero.mpr hne
    have h1 := h59 q (q0Val q u) hq0 hq hdvd frakF frakF' hF hF' ha n m n' m' (u0Val q u : ℤ) hcop
    have hgle : (Int.gcd Δ (q0Val q u) : ℝ) ≤ |(Δ : ℝ)| := by
      have hnat : Int.gcd Δ (q0Val q u) ≤ Δ.natAbs :=
        Nat.le_of_dvd (Int.natAbs_pos.mpr hΔ) (Nat.gcd_dvd_left _ _)
      have hcast : ((Δ.natAbs : ℕ) : ℝ) = |(Δ : ℝ)| := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      rw [← hcast]
      exact_mod_cast hnat
    have hrpow : ((Int.gcd Δ (q0Val q u) : ℕ) : ℝ) ^ (1 / 2 : ℝ) ≤ |(Δ : ℝ)| ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hgle (by norm_num)
    calc ‖Sec5b.Ssum q (q0Val q u) frakF frakF' n m n' m' (u0Val q u : ℤ)‖
        ≤ C * Ffac * ((Int.gcd Δ (q0Val q u) : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
          simpa [Ffac, Δ, mul_assoc] using h1
      _ ≤ C * Ffac * |(Δ : ℝ)| ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left hrpow (mul_nonneg (le_of_lt hC) hFfac_nonneg)
      _ ≤ (Real.sqrt 2 * C) * Ffac * |(Δ : ℝ)| ^ (1 / 2 : ℝ) := by
          have hnonneg : 0 ≤ C * Ffac * |(Δ : ℝ)| ^ (1 / 2 : ℝ) := by positivity
          nlinarith
      _ = _ := by ring
  · have hodd_u : Odd u := Nat.not_even_iff_odd.mp he
    by_cases ho : Odd (q0Val q u)
    · simp only [SsumEff, effM, he, ho, hodd_u, and_self, ↓reduceIte]
      set Δ : ℤ := frakF.form.eval (2 * m) (-n) - frakF'.form.eval (2 * m') (-n')
      have hΔ : Δ ≠ 0 := by
        simp only [effM, hodd_u, ho, and_self, ↓reduceIte] at hne
        exact sub_ne_zero.mpr hne
      have hcop4 : Int.gcd (4 * (u0Val q u : ℤ)) (q0Val q u) = 1 := by
        have h2 : Nat.Coprime 2 (q0Val q u) := Nat.Coprime.symm ho.coprime_two_right
        have h4 : Nat.Coprime 4 (q0Val q u) := by
          have := h2.pow_left 2
          norm_num at this
          exact this
        have hmul : Nat.Coprime (4 * u0Val q u) (q0Val q u) :=
          h4.mul_left (coprime_u0Val_q0Val hq)
        have hcast : (4 * (u0Val q u : ℤ)).natAbs = 4 * u0Val q u := by
          exact_mod_cast Int.natAbs_natCast (4 * u0Val q u)
        rw [Int.gcd, hcast]
        exact hmul
      have h1 := h59 q (q0Val q u) hq0 hq hdvd frakF frakF' hF hF' ha
        n (2 * m) n' (2 * m') (4 * (u0Val q u : ℤ)) hcop4
      have hgle : (Int.gcd Δ (q0Val q u) : ℝ) ≤ |(Δ : ℝ)| := by
        have hnat : Int.gcd Δ (q0Val q u) ≤ Δ.natAbs :=
          Nat.le_of_dvd (Int.natAbs_pos.mpr hΔ) (Nat.gcd_dvd_left _ _)
        have hcast : ((Δ.natAbs : ℕ) : ℝ) = |(Δ : ℝ)| := by
          rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
        rw [← hcast]
        exact_mod_cast hnat
      have hrpow : ((Int.gcd Δ (q0Val q u) : ℕ) : ℝ) ^ (1 / 2 : ℝ) ≤ |(Δ : ℝ)| ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hgle (by norm_num)
      calc ‖Sec5b.Ssum q (q0Val q u) frakF frakF' n (2 * m) n' (2 * m') (4 * (u0Val q u : ℤ))‖
          ≤ C * Ffac * ((Int.gcd Δ (q0Val q u) : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
            simpa [Ffac, Δ, mul_assoc] using h1
        _ ≤ C * Ffac * |(Δ : ℝ)| ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_left hrpow (mul_nonneg (le_of_lt hC) hFfac_nonneg)
        _ ≤ (Real.sqrt 2 * C) * Ffac * |(Δ : ℝ)| ^ (1 / 2 : ℝ) := by
            have hnonneg : 0 ≤ C * Ffac * |(Δ : ℝ)| ^ (1 / 2 : ℝ) := by positivity
            nlinarith
        _ = _ := by ring
    · simp only [SsumEff, effM, he, ho, and_false, ↓reduceIte]
      set q₁ : ℕ := q0Val q u / 2
      have hq0_eq : q0Val q u = 2 * q₁ := by
        obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp ho
        omega
      set Δ : ℤ := frakF.form.eval m (-n) - frakF'.form.eval m' (-n')
      have hΔ : Δ ≠ 0 := by
        simp only [effM, ho, and_false, ↓reduceIte] at hne
        exact sub_ne_zero.mpr hne
      have hterm : ∀ (s s' : ℤ), ((q₁ : ℤ) ∣ s) → ((q₁ : ℤ) ∣ s') →
          ‖Sec5b.Ssum q (q0Val q u) frakF frakF' (n + s) m (n' + s') m' (u0Val q u : ℤ)‖ ≤
            Real.sqrt 2 * C * Ffac * |(Δ : ℝ)| ^ (1 / 2 : ℝ) := by
        intro s s' hs hs'
        have h1 := h59 q (q0Val q u) hq0 hq hdvd frakF frakF' hF hF' ha
          (n + s) m (n' + s') m' (u0Val q u : ℤ) hcop
        set Δ₁ : ℤ := frakF.form.eval m (-(n + s)) - frakF'.form.eval m' (-(n' + s'))
        have hsub : (q₁ : ℤ) ∣ (Δ₁ - Δ) := by
          have heq : Δ₁ - Δ =
              (frakF.form.eval m (-(n + s)) - frakF.form.eval m (-n)) -
              (frakF'.form.eval m' (-(n' + s')) - frakF'.form.eval m' (-n')) := by ring
          rw [heq]
          exact dvd_sub (dvd_trans hs (eval_shift_sub_dvd frakF.form m n s))
            (dvd_trans hs' (eval_shift_sub_dvd frakF'.form m' n' s'))
        have hgle_nat : Int.gcd Δ₁ (q0Val q u) ≤ 2 * Δ.natAbs := by
          rw [hq0_eq]
          exact int_gcd_two_mul_le hΔ hsub
        have hgle : (Int.gcd Δ₁ (q0Val q u) : ℝ) ≤ 2 * |(Δ : ℝ)| := by
          have hcast : ((Δ.natAbs : ℕ) : ℝ) = |(Δ : ℝ)| := by
            rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
          rw [← hcast]
          exact_mod_cast hgle_nat
        have hrpow : ((Int.gcd Δ₁ (q0Val q u) : ℕ) : ℝ) ^ (1 / 2 : ℝ) ≤
            Real.sqrt 2 * |(Δ : ℝ)| ^ (1 / 2 : ℝ) := by
          calc ((Int.gcd Δ₁ (q0Val q u) : ℕ) : ℝ) ^ (1 / 2 : ℝ)
              ≤ (2 * |(Δ : ℝ)|) ^ (1 / 2 : ℝ) :=
                Real.rpow_le_rpow (by positivity) hgle (by norm_num)
            _ = (2 : ℝ) ^ (1 / 2 : ℝ) * |(Δ : ℝ)| ^ (1 / 2 : ℝ) :=
                Real.mul_rpow (by norm_num) (abs_nonneg _)
            _ = Real.sqrt 2 * |(Δ : ℝ)| ^ (1 / 2 : ℝ) := by rw [Real.sqrt_eq_rpow]
        calc ‖Sec5b.Ssum q (q0Val q u) frakF frakF' (n + s) m (n' + s') m' (u0Val q u : ℤ)‖
            ≤ C * Ffac * ((Int.gcd Δ₁ (q0Val q u) : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
              simpa [Ffac, Δ₁, mul_assoc] using h1
          _ ≤ C * Ffac * (Real.sqrt 2 * |(Δ : ℝ)| ^ (1 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_left hrpow (mul_nonneg (le_of_lt hC) hFfac_nonneg)
          _ = Real.sqrt 2 * C * Ffac * |(Δ : ℝ)| ^ (1 / 2 : ℝ) := by ring
      have hb1 : ‖Sec5b.Ssum q (q0Val q u) frakF frakF' n m n' m' (u0Val q u : ℤ)‖ ≤
          Real.sqrt 2 * C * Ffac * |(Δ : ℝ)| ^ (1 / 2 : ℝ) := by
        simpa using hterm 0 0 (dvd_zero _) (dvd_zero _)
      have hb2 : ‖Sec5b.Ssum q (q0Val q u) frakF frakF' (n + (q₁ : ℤ)) m n' m' (u0Val q u : ℤ)‖ ≤
          Real.sqrt 2 * C * Ffac * |(Δ : ℝ)| ^ (1 / 2 : ℝ) := by
        simpa using hterm (q₁ : ℤ) 0 dvd_rfl (dvd_zero _)
      have hb3 : ‖Sec5b.Ssum q (q0Val q u) frakF frakF' n m (n' + (q₁ : ℤ)) m' (u0Val q u : ℤ)‖ ≤
          Real.sqrt 2 * C * Ffac * |(Δ : ℝ)| ^ (1 / 2 : ℝ) := by
        simpa using hterm 0 (q₁ : ℤ) (dvd_zero _) dvd_rfl
      have hb4 : ‖Sec5b.Ssum q (q0Val q u) frakF frakF' (n + (q₁ : ℤ)) m (n' + (q₁ : ℤ)) m'
          (u0Val q u : ℤ)‖ ≤ Real.sqrt 2 * C * Ffac * |(Δ : ℝ)| ^ (1 / 2 : ℝ) :=
        hterm (q₁ : ℤ) (q₁ : ℤ) dvd_rfl dvd_rfl
      have hnorm4 : ‖(1 : ℂ) / 4‖ = (1 : ℝ) / 4 := by norm_num
      rw [norm_mul, hnorm4]
      have htri1 := norm_add_le
        (Sec5b.Ssum q (q0Val q u) frakF frakF' n m n' m' (u0Val q u : ℤ) +
         Sec5b.Ssum q (q0Val q u) frakF frakF' (n + (q₁ : ℤ)) m n' m' (u0Val q u : ℤ) +
         Sec5b.Ssum q (q0Val q u) frakF frakF' n m (n' + (q₁ : ℤ)) m' (u0Val q u : ℤ))
        (Sec5b.Ssum q (q0Val q u) frakF frakF' (n + (q₁ : ℤ)) m (n' + (q₁ : ℤ)) m'
          (u0Val q u : ℤ))
      have htri2 := norm_add_le
        (Sec5b.Ssum q (q0Val q u) frakF frakF' n m n' m' (u0Val q u : ℤ) +
         Sec5b.Ssum q (q0Val q u) frakF frakF' (n + (q₁ : ℤ)) m n' m' (u0Val q u : ℤ))
        (Sec5b.Ssum q (q0Val q u) frakF frakF' n m (n' + (q₁ : ℤ)) m' (u0Val q u : ℤ))
      have htri3 := norm_add_le
        (Sec5b.Ssum q (q0Val q u) frakF frakF' n m n' m' (u0Val q u : ℤ))
        (Sec5b.Ssum q (q0Val q u) frakF frakF' (n + (q₁ : ℤ)) m n' m' (u0Val q u : ℤ))
      have hmul_assoc : Real.sqrt 2 * C * Ffac * |(Δ : ℝ)| ^ (1 / 2 : ℝ) =
          Real.sqrt 2 * C * ((q : ℝ) / (q0Val q u : ℝ)) ^ 5 *
            (((Int.gcd (frakF.shift ^ 2) (q0Val q u : ℤ) : ℕ) : ℝ) / (q : ℝ) ^ (9 / 8 : ℝ)) *
            |(Δ : ℝ)| ^ (1 / 2 : ℝ) := by
        simp only [Ffac]; ring
      linarith

/-! ### 2. Lemma 9.1 (eq. 9.6, pp. 48–49) -/

/-- Paper: §9, Lemma 9.1, eq. (9.6), pp. 48–49.
Deviation: E-901. Symmetric frequency box cutoff $L = \lceil N^{\varepsilon_0} U Q / X \rceil$
for any slack exponent $\varepsilon_0 > 0$. Taking $\varepsilon_0 = 10^{-5}$ gives
`stdBoxCutoff` (used in Propositions 9.2–9.3), while taking $\varepsilon_0 = (\delta - 1)/1000$
in Proposition 9.4 avoids any numerical lower bound on $\delta - 1$ beyond `Sec3.one_lt_delta`. -/
@[expose] noncomputable def boxCutoff (ε₀ : ℝ) (P : Sec3.CircleParams) (N Q : ℝ) : ℕ :=
  ⌈N ^ ε₀ * P.U N * Q / Sec3.paramX N⌉₊

/-- Paper: §9, Lemma 9.1, eq. (9.6), pp. 48–49.
Deviation: E-901. Standard frequency box cutoff
$L = \lceil N^{1/100000} U Q / X \rceil$ (`boxCutoff (1 / 100000)`). -/
@[expose] noncomputable def stdBoxCutoff (P : Sec3.CircleParams) (N Q : ℝ) : ℕ :=
  boxCutoff ((1 : ℝ) / 100000) P N Q

open scoped Classical in
/-- Paper: §9, Lemma 9.1, eq. (9.6), pp. 48–49.
Deviation: E-901. Truncated modular-sum bound of eq. (9.6) over symmetric frequencies
`n, m, n', m' ∈ Sec5b.symBox L`, handling both even and odd $u$ via `SsumEff`, for any
selection predicate `Pred`. -/
@[expose] noncomputable def lemma9_1RHS (v : Fin 4 → ℤ) (P : Sec3.CircleParams) (N Q : ℝ)
    (L : ℕ) (Pred : ℕ → ℕ → (Gamma × Gamma) → (Gamma × Gamma) → ℤ → ℤ → ℤ → ℤ → Prop) : ℝ :=
  (P.U N * Sec3.paramX N ^ 3 / (Q * Sec3.paramT N)) *
    ∑ u ∈ Finset.Ico 1 ⌈P.U N⌉₊, (1 / ((u : ℝ) ^ 4)) *
      ∑ q ∈ Finset.Ico ⌈Q⌉₊ ⌈2 * Q⌉₊,
        ∑ n ∈ Sec5b.symBox L, ∑ m ∈ Sec5b.symBox L,
          ∑ n' ∈ Sec5b.symBox L, ∑ m' ∈ Sec5b.symBox L,
            ∑ p ∈ Sec3.familyPairs v P N, ∑ p' ∈ Sec3.familyPairs v P N,
              if Pred u q p p' n m n' m' then
                ‖SsumEff q u (Sec5b.tag v p) (Sec5b.tag v p') n m n' m'‖
              else 0

/-- Paper: §9, eq. (9.9), p. 50.
Deviation: E-904. Exact additive partition of the nonnegative diagonal majorant `lemma9_1RHS`
(from eq. (9.6)) into its matching-dual (`dualEqPred`) and distinct-dual (`dualNePred`) parts,
preserving the printed equality $\mathcal{I}_Q^{(=)} = \mathcal{I}_Q^{(=, =)} +
\mathcal{I}_Q^{(=, \neq)}$ upon returning to (9.6). -/
theorem lemma9_1RHS_diag_eq_add (v : Fin 4 → ℤ) (P : Sec3.CircleParams)
    (N Q : ℝ) (L : ℕ) :
    lemma9_1RHS v P N Q L (diagPred v) =
      lemma9_1RHS v P N Q L (dualEqPred v) +
      lemma9_1RHS v P N Q L (dualNePred v) := by
  classical
  unfold lemma9_1RHS
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← mul_add]
  congr 1
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ =>
    Finset.sum_congr rfl fun n _ =>
      Finset.sum_congr rfl fun m _ =>
        Finset.sum_congr rfl fun n' _ =>
          Finset.sum_congr rfl fun m' _ =>
            Finset.sum_congr rfl fun p _ =>
              Finset.sum_congr rfl fun p' _ => ?_
  by_cases h1 : (Sec5b.tag v p').shift = (Sec5b.tag v p).shift
  · by_cases h2 :
        (Sec5b.tag v p).form.eval (effM u (q0Val q u) m) (-n) =
          (Sec5b.tag v p').form.eval (effM u (q0Val q u) m') (-n')
    · simp [diagPred, dualEqPred, dualNePred, h1, h2]
    · simp [diagPred, dualEqPred, dualNePred, h1, h2]
  · simp [diagPred, dualEqPred, dualNePred, h1]

section Truncation

open scoped ContDiff
open Sec3 Sec5b Finset

private theorem charNorm (t : ℝ) : ‖eChar t‖ = 1 := by
  rw [eChar, Complex.norm_exp]
  simp

private theorem charAdd (x y : ℝ) : eChar (x + y) = eChar x * eChar y := by
  rw [eChar, Complex.ofReal_add, mul_add, Complex.exp_add]
  rfl

private theorem charLower {ξ : ℝ} (hξ : |ξ| ≤ 1 / 2) :
    4 * |ξ| ≤ ‖eChar ξ - 1‖ := by
  have hπ := Real.pi_pos
  have he : eChar ξ = Complex.exp (Complex.I * ((2 * Real.pi * ξ : ℝ) : ℂ)) := by
    rw [eChar]
    congr 1
    push_cast
    ring
  rw [he, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2), show 2 * Real.pi * ξ / 2 = Real.pi * ξ by ring]
  have h := Real.mul_abs_le_abs_sin (x := Real.pi * ξ) (by
    rw [abs_mul, abs_of_pos hπ]
    nlinarith)
  rw [abs_mul, abs_of_pos hπ, ← mul_assoc, div_mul_cancel₀ _ hπ.ne'] at h
  linarith

-- Translate the sampling grid by a single mesh. The two boundary terms vanish.
private noncomputable def gridSum (g : ℝ × ℝ × ℝ → ℂ) (a : ℝ × ℝ)
    (m : ℕ) (h ξ t : ℝ) : ℂ :=
  ∑ j ∈ range m, g (t + h * j, a) * eChar (-(ξ * j))

private theorem gridShift (g : ℝ × ℝ × ℝ → ℂ)
    (hg : ∀ x : ℝ × ℝ × ℝ, x.1 ∉ Set.Icc (1 : ℝ) 2 → g x = 0)
    (a : ℝ × ℝ) (m : ℕ) (h ξ t : ℝ) (ht : 0 ≤ t) (ht' : t < 1) (hm : 2 < h * m) :
    gridSum g a m h ξ (t + h) = eChar ξ * gridSum g a m h ξ t := by
  let F := fun j : ℕ => g (t + h * j, a) * eChar (-(ξ * j))
  have h0 : F 0 = 0 := by
    simp only [F, Nat.cast_zero, mul_zero, add_zero, hg (t, a) (fun hx => ht'.not_ge hx.1),
      zero_mul]
  have hend : F m = 0 := by
    dsimp only [F]
    rw [hg (t + h * m, a) (fun hx => (by linarith : 2 < t + h * m).not_ge hx.2),
      zero_mul]
  have he := (sum_range_succ' F m).symm.trans (sum_range_succ F m)
  rw [h0, hend, add_zero, add_zero] at he
  rw [gridSum, show gridSum g a m h ξ t = ∑ j ∈ range m, F j from rfl, ← he, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [F, Nat.cast_add, Nat.cast_one]
  rw [mul_left_comm, ← charAdd, show ξ + -(ξ * (j + 1 : ℝ)) = -(ξ * j) by ring,
    show t + h * (j + 1 : ℝ) = t + h + h * j by ring]

private noncomputable def partialGrid (g : ℝ × ℝ × ℝ → ℂ) (x : ℝ × ℝ × ℝ) :=
  fderiv ℝ g x (1, 0)

private theorem gridDeriv {g : ℝ × ℝ × ℝ → ℂ} (hg : ContDiff ℝ ∞ g)
    (a : ℝ × ℝ) (m : ℕ) (h ξ t : ℝ) :
    HasDerivAt (gridSum g a m h ξ) (gridSum (partialGrid g) a m h ξ t) t := by
  refine HasDerivAt.fun_sum (A := fun j : ℕ => fun s : ℝ =>
    g (s + h * j, a) * eChar (-(ξ * j))) (fun j _ => ?_)
  have hj := HasDerivAt.prodMk ((hasDerivAt_id' t).add_const (h * j)) (hasDerivAt_const t a)
  exact (((hg.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hj).mul_const _)

-- Summation by parts on the translated grid. Its difference over h equals
-- (e(ξ) - 1) times the sum. The mean value bound therefore gains 1/R per
-- derivative, uniformly over the compact square of phase parameters.
private theorem gridDecay (k : ℕ) (K : ℝ) (g : ℝ × ℝ × ℝ → ℂ) (hg : ContDiff ℝ ∞ g)
    (hs : ∀ x : ℝ × ℝ × ℝ, x.1 ∉ Set.Icc (1 : ℝ) 2 → g x = 0) :
    ∃ D : ℝ, 0 < D ∧ ∀ (a : ℝ × ℝ), |a.1| ≤ K → |a.2| ≤ K →
      ∀ (m : ℕ) (h ξ R t : ℝ), 0 < h → 2 < h * m → 0 < R → R * h ≤ ‖eChar ξ - 1‖ →
      0 ≤ t → t + k * h < 1 → ‖gridSum g a m h ξ t‖ ≤ D * m / R ^ k := by
  induction k generalizing g with
  | zero =>
    have hK := isCompact_Icc (a := -K) (b := K)
    have hbox := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).prod (hK.prod hK)
    obtain ⟨D, hD⟩ := hbox.exists_bound_of_continuousOn hg.continuous.continuousOn
    refine ⟨max 1 D, lt_of_lt_of_le one_pos (le_max_left _ _), fun a ha hb m h ξ R t _ _ _ _ _ _ => ?_⟩
    rw [pow_zero, div_one, mul_comm, gridSum]
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_card_nsmul _ _ (max 1 D) ?_).trans ?_
    · intro j hj
      rw [norm_mul, charNorm, mul_one]
      by_cases hx : t + h * j ∈ Set.Icc (1 : ℝ) 2
      · exact (hD (_, a) ⟨hx, abs_le.mp ha, abs_le.mp hb⟩).trans (le_max_right _ _)
      · rw [hs _ hx, norm_zero]
        exact le_trans zero_le_one (le_max_left _ _)
    · simp [nsmul_eq_mul]
  | succ k ih =>
    have hd : ContDiff ℝ ∞ (partialGrid g) :=
      (hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have hz : ∀ x : ℝ × ℝ × ℝ, x.1 ∉ Set.Icc (1 : ℝ) 2 → partialGrid g x = 0 := by
      intro x hx
      have he : g =ᶠ[nhds x] fun _ => (0 : ℂ) := by
        filter_upwards [(continuous_fst.continuousAt (x := x))
          (isClosed_Icc.isOpen_compl.mem_nhds hx)] with y hy using hs y hy
      rw [partialGrid, he.fderiv_eq, fderiv_const_apply, zero_apply]
    obtain ⟨D, hD, ih'⟩ := ih _ hd hz
    refine ⟨D, hD, fun a ha hb m h ξ R t hh hm hR hξ ht hk => ?_⟩
    push_cast at hk
    have hkh : 0 ≤ (k : ℝ) * h := by positivity
    have hbnd : ∀ s ∈ Set.Icc t (t + h), ‖deriv (gridSum g a m h ξ) s‖ ≤ D * m / R ^ k := by
      intro s hs'
      rw [(gridDeriv hg a m h ξ s).deriv]
      exact ih' a ha hb m h ξ R s hh hm hR hξ (ht.trans hs'.1) (by linarith [hs'.2])
    have hv := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun s _ => (gridDeriv hg a m h ξ s).differentiableAt) hbnd (convex_Icc _ _)
      (Set.left_mem_Icc.mpr (by linarith)) (Set.right_mem_Icc.mpr (by linarith))
    rw [gridShift g hs a m h ξ t ht (by nlinarith) hm, ← sub_one_mul, norm_mul,
      add_sub_cancel_left, Real.norm_eq_abs, abs_of_pos hh] at hv
    rw [pow_succ, ← div_div, le_div_iff₀ hR]
    apply le_of_mul_le_mul_right _ hh
    exact (le_of_eq (by ring : ‖gridSum g a m h ξ t‖ * R * h =
      R * h * ‖gridSum g a m h ξ t‖)).trans ((mul_le_mul_of_nonneg_right hξ (norm_nonneg _)).trans hv)

private noncomputable def chirp (Υ : SmoothWeight) (x : ℝ × ℝ × ℝ) : ℂ :=
  (Υ x.1 : ℂ) * eChar (x.2.1 * x.1 ^ 2 + x.2.2 * x.1)

private theorem chirpSmooth (Υ : SmoothWeight) : ContDiff ℝ ∞ (chirp Υ) := by
  have h : ContDiff ℝ ∞ (fun x : ℝ × ℝ × ℝ => x.2.1 * x.1 ^ 2 + x.2.2 * x.1) :=
    (contDiff_snd.fst.mul (contDiff_fst.pow 2)).add (contDiff_snd.snd.mul contDiff_fst)
  exact (Complex.ofRealCLM.contDiff.comp (Υ.contDiff.comp contDiff_fst)).mul
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp h)).cexp

private theorem weightSupport (Υ : SmoothWeight) {x : ℝ} (hx : Υ x ≠ 0) : x ∈ Set.Icc (1 : ℝ) 2 :=
  Υ.tsupport_subset (subset_tsupport _ hx)

private theorem chirpSupport (Υ : SmoothWeight) (x : ℝ × ℝ × ℝ)
    (hx : x.1 ∉ Set.Icc (1 : ℝ) 2) : chirp Υ x = 0 := by
  have he : Υ x.1 = 0 := by_contra fun hn => hx (weightSupport Υ hn)
  rw [chirp, he, Complex.ofReal_zero, zero_mul]

private theorem weightSlope (Υ : SmoothWeight) :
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
    have hderiv0 : deriv Υ x = 0 := by
      rw [hev.deriv_eq, deriv_const]
    rw [hderiv0, norm_zero]
    exact le_max_left _ _

private theorem gridCell (Υ : SmoothWeight) {L h : ℝ} (hh : 0 < h)
    (hL : 0 ≤ L) (hder : ∀ x, ‖deriv Υ x‖ ≤ L) (j : ℕ) :
    h * Υ (h * j) ≤ (∫ x in h * j..h * ↑(j+1), Υ x) + L * h ^ 2 := by
  have hd := Υ.contDiff.differentiable (by simp)
  have hi := Υ.contDiff.continuous.intervalIntegrable (μ := MeasureTheory.volume)
    (h * j) (h * ↑(j+1))
  have he : h * ↑(j+1) - h * j = h := by push_cast; ring
  have hlo : h * j ≤ h * ↑(j+1) := by linarith
  have hb : ∀ x ∈ Set.Icc (h * j) (h * ↑(j+1)), Υ (h * j) ≤ Υ x + L * h := by
    intro x hx
    have hv := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := Υ)
      (fun y _ => hd y) (fun y _ => hder y) convex_univ (Set.mem_univ x)
      (Set.mem_univ (h * j))
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hx.1)] at hv
    linarith [(le_abs_self _).trans hv, mul_le_mul_of_nonneg_left hx.2 hL, congrArg (fun z => L * z) he]
  have hm := intervalIntegral.integral_mono_on hlo intervalIntegrable_const
    (hi.add intervalIntegrable_const) hb
  rw [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_add hi
    intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul, he] at hm
  linarith

-- The main box constant must be independent of the chosen unit-mass weight.
private theorem gridMass (Υ : SmoothWeight) :
    ∃ H : ℝ, 0 < H ∧ ∀ h : ℝ, 0 < h → h ≤ H →
      (∑ j ∈ range ⌈3 / h⌉₊, Υ (h * j)) ≤ 2 / h := by
  obtain ⟨L, hL, hder⟩ := weightSlope Υ
  refine ⟨1 / (4 * L + 1), by positivity, fun h hh hH => ?_⟩
  let m := ⌈3 / h⌉₊
  have h4 : h * (4 * L + 1) ≤ 1 := (le_div_iff₀ (by positivity)).mp hH
  have hmh : m * h ≤ (4 : ℝ) := by
    have hle : (m : ℝ) < 3 / h + 1 := Nat.ceil_lt_add_one (by positivity)
    have hlt := (lt_div_iff₀ hh).mp (show (m : ℝ) - 1 < 3 / h by linarith)
    nlinarith
  have hint : (∑ j ∈ range m, ∫ x in h * j..h * ↑(j+1), Υ x) ≤ 1 := by
    have hc := Υ.contDiff.continuous
    rw [intervalIntegral.sum_integral_adjacent_intervals (a := fun i : ℕ => h * i)
      (fun j _ => hc.intervalIntegrable _ _), Nat.cast_zero, mul_zero,
      intervalIntegral.integral_of_le (by positivity)]
    have hcs : HasCompactSupport Υ :=
      HasCompactSupport.of_support_subset_isCompact isCompact_Icc
        (fun x hx => Υ.tsupport_subset (subset_tsupport _ hx))
    exact (MeasureTheory.setIntegral_le_integral (hc.integrable_of_hasCompactSupport hcs)
      (Filter.Eventually.of_forall Υ.nonneg)).trans_eq Υ.integral_eq_one
  have hs := sum_le_sum (s := range m) (fun j _ => gridCell Υ hh hL hder j)
  rw [← mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at hs
  rw [le_div_iff₀ hh, mul_comm]
  have h4' := mul_le_mul_of_nonneg_right hmh (show 0 ≤ L * h by positivity)
  linarith

private noncomputable def wave (Υ : SmoothWeight) (h ξ A : ℝ) (i : ℕ) : ℂ :=
  (Υ (h * i) : ℂ) * eChar (-(ξ * i)) * eChar (A * (h * i) ^ 2)

private theorem waveNorm (Υ : SmoothWeight) (h ξ A : ℝ) (i : ℕ) :
    ‖wave Υ h ξ A i‖ = Υ (h * i) := by
  rw [wave, norm_mul, norm_mul, charNorm, charNorm, mul_one, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Υ.nonneg _)]

private noncomputable def waveSum (Υ : SmoothWeight) (h l ξ η A B C : ℝ) : ℂ :=
  ∑ j ∈ range ⌈3 / l⌉₊, ∑ i ∈ range ⌈3 / h⌉₊,
    wave Υ h ξ A i * eChar (B * (l * j) * (h * i)) * wave Υ l η C j

private theorem waveSwap (Υ : SmoothWeight) (h l ξ η A B C : ℝ) :
    waveSum Υ h l ξ η A B C = waveSum Υ l h η ξ C B A := by
  rw [waveSum, waveSum, sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [show B * (l * j) * (h * i) = B * (h * i) * (l * j) by ring]
  ring

-- Separate the variables, keeping the mixed term in the linear coefficient
-- of the inner sum. Interchanging the grid axes gives decay in either variable.
private theorem waveEstimate (Υ : SmoothWeight) (K : ℝ) (k : ℕ) :
    ∃ D H : ℝ, 0 < D ∧ 0 < H ∧ ∀ h l ξ η A B C R : ℝ,
    0 < h → h ≤ H → 0 < l → l ≤ H → |A| ≤ K → |B| ≤ 2 * K → 0 < R →
    ‖waveSum Υ h l ξ η A B C‖ ≤ 4 / (h * l) ∧
    (R * h ≤ ‖eChar ξ - 1‖ → ‖waveSum Υ h l ξ η A B C‖ ≤ 4 / (h * l) * (D / R ^ k)) := by
  obtain ⟨D, hD, hdecay⟩ := gridDecay k (6 * |K|) _ (chirpSmooth Υ) (chirpSupport Υ)
  obtain ⟨H, hH, hmass⟩ := gridMass Υ
  refine ⟨2 * D, min H (1 / (k + 1 : ℝ)), by positivity, by positivity,
    fun h l ξ η A B C R hh hH' hl hl' hA hB hR => ?_⟩
  rw [le_min_iff] at hH' hl'
  have hb : ∀ (E : ℝ), 0 ≤ E →
      (∀ j ∈ range ⌈3 / l⌉₊,
        ‖gridSum (chirp Υ) (A, B * (l * j)) ⌈3 / h⌉₊ h ξ 0‖ ≤ E) →
      ‖waveSum Υ h l ξ η A B C‖ ≤ E * (2 / l) := by
    intro E hE hinner
    rw [waveSum]
    refine (norm_sum_le _ _).trans (le_trans ?_
      (mul_le_mul_of_nonneg_left (hmass l hl hl'.1) hE))
    rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    have hj' := hinner j hj
    simp only [gridSum, chirp, zero_add, charAdd] at hj'
    rw [← sum_mul, norm_mul, waveNorm]
    refine mul_le_mul_of_nonneg_right (le_trans (le_of_eq ?_) hj') (Υ.nonneg _)
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [wave]
    ring
  constructor
  · refine (hb (2 / h) (by positivity) ?_).trans_eq (by ring)
    intro j _
    rw [gridSum]
    refine (norm_sum_le _ _).trans (le_trans ?_ (hmass h hh hH'.1))
    refine sum_le_sum fun i _ => ?_
    rw [chirp, norm_mul, norm_mul, charNorm, charNorm, mul_one, mul_one, zero_add,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Υ.nonneg _)]
  · intro hξ
    refine (hb (D * (4 / h) / R ^ k) (by positivity) ?_).trans_eq (by ring)
    intro j hj
    have hj' := (lt_div_iff₀ hl).mp (Nat.lt_ceil.mp (mem_range.mp hj))
    have hm := (div_le_iff₀ hh).mp (Nat.le_ceil (3 / h))
    have hk := (le_div_iff₀ (by positivity)).mp hH'.2
    have hmk : (⌈3 / h⌉₊ : ℝ) ≤ 4 / h := by
      have hlt := Nat.ceil_lt_add_one (a := 3 / h) (by positivity)
      apply le_div_iff₀ hh |>.mpr
      have := (lt_div_iff₀ hh).mp (sub_lt_iff_lt_add.mpr hlt)
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    refine (hdecay (A, B * (l * j)) (by dsimp; linarith [le_abs_self K, abs_nonneg K]) ?_
      _ h ξ R 0 hh (by linarith) hR hξ le_rfl (by nlinarith)).trans ?_
    · dsimp only
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ l * (j : ℝ))]
      nlinarith [le_abs_self K, abs_nonneg B]
    · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmk hD.le) (by positivity)

private theorem gridIndex (Υ : SmoothWeight) {h : ℝ} (hh : 0 < h) {i : ℤ}
    (hi : Υ (h * i) ≠ 0) : ∃ j ∈ range ⌈3 / h⌉₊, (j : ℤ) = i := by
  obtain ⟨hl, hu⟩ := weightSupport Υ hi
  have hi0 : (0 : ℝ) ≤ i := by nlinarith
  have he := Int.toNat_of_nonneg (show (0 : ℤ) ≤ i by exact_mod_cast hi0)
  refine ⟨i.toNat, mem_range.mpr (Nat.lt_ceil.mpr ((lt_div_iff₀ hh).mpr ?_)), he⟩
  rw [← Int.cast_natCast, he]
  linarith

private theorem gridExpand (Υ : SmoothWeight) {h l : ℝ} (hh : 0 < h) (hl : 0 < l)
    (F : ℤ × ℤ → ℂ) (G : ℕ → ℕ → ℂ)
    (hs : ∀ z, F z ≠ 0 → Υ (h * z.1) ≠ 0 ∧ Υ (l * z.2) ≠ 0)
    (he : ∀ i j : ℕ, F (↑i, ↑j) = G i j) :
    (∑ᶠ z, F z) = ∑ j ∈ range ⌈3 / l⌉₊, ∑ i ∈ range ⌈3 / h⌉₊, G i j := by
  let s := range ⌈3 / l⌉₊ ×ˢ range ⌈3 / h⌉₊
  let e := fun z : ℕ × ℕ => ((z.2 : ℤ), (z.1 : ℤ))
  have hi : Function.Injective e := by
    intro x y hxy
    simp only [e, Prod.mk.injEq, Nat.cast_inj] at hxy
    exact Prod.ext hxy.2 hxy.1
  have hsub : Function.support F ⊆ (↑(s.image e) : Set (ℤ × ℤ)) := by
    intro z hz
    obtain ⟨hz₁, hz₂⟩ := hs z hz
    obtain ⟨i, hi, hei⟩ := gridIndex Υ hh hz₁
    obtain ⟨j, hj, hej⟩ := gridIndex Υ hl hz₂
    exact mem_image.mpr ⟨(j, i), mem_product.mpr ⟨hj, hi⟩, Prod.ext hei hej⟩
  rw [finsum_eq_sum_of_support_subset _ hsub, sum_image hi.injOn, sum_product]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => he i j

private theorem gridPhase (f : BinaryQuadForm) (Υ : SmoothWeight) {X : ℝ} (hX : 0 < X)
    (u : ℕ) (β ξ η : ℝ) (d : ℤ) (i j : ℕ) :
    ((Υ ((d : ℝ) * u * i / X) * Υ ((u : ℝ) * j / X) : ℝ) : ℂ) *
        eChar (-(ξ * i) - η * j) * eChar (β * (u : ℝ) ^ 2 * (f.eval (d * i) j : ℝ)) =
      wave Υ (d * (u : ℝ) / X) ξ (β * X ^ 2 * f.A) i *
        eChar (2 * (β * X ^ 2 * f.B) * (u / X * j) * (d * (u : ℝ) / X * i)) *
        wave Υ (u / X) η (β * X ^ 2 * f.C) j := by
  have hp : β * (u : ℝ) ^ 2 * (f.eval (d * i) j : ℝ) =
      β * X ^ 2 * f.A * (d * (u : ℝ) / X * i) ^ 2 +
      2 * (β * X ^ 2 * f.B) * (u / X * j) * (d * (u : ℝ) / X * i) +
      β * X ^ 2 * f.C * (u / X * j) ^ 2 := by
    rw [BinaryQuadForm.eval]
    push_cast
    field_simp
  rw [hp, sub_eq_add_neg, charAdd, charAdd, charAdd, Complex.ofReal_mul,
    ← div_mul_eq_mul_div, ← div_mul_eq_mul_div, wave, wave]
  ring_nf

private theorem lambdaGrid (f : BinaryQuadForm) (Υ : SmoothWeight) {X : ℝ} (hX : 0 < X)
    (β : ℝ) (q u : ℕ) (hu : 1 ≤ u) (n m : ℤ) :
    ∃ h : ℝ, u / X ≤ h ∧ h ≤ 2 * u / X ∧
      lambdaEff f Υ X β q u n m =
        waveSum Υ h (u / X) (n / (q0Val q u : ℝ)) (m / (q0Val q u : ℝ))
          (β * X ^ 2 * f.A) (2 * (β * X ^ 2 * f.B)) (β * X ^ 2 * f.C) := by
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  have hle : u / X ≤ 2 * (u : ℝ) / X := div_le_div_of_nonneg_right (by linarith) hX.le
  rw [lambdaEff]
  split
  · refine ⟨_, hle, le_rfl, ?_⟩
    rw [lambdaFOdd, waveSum]
    refine gridExpand Υ (by positivity) (by positivity) _ _ ?_ ?_
    · intro z hz
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
      constructor <;> intro he <;> simp [he] at hz
    · intro i j
      simpa only [Int.cast_natCast, Int.cast_ofNat] using
        gridPhase f Υ hX u β (n / (q0Val q u : ℝ)) (m / (q0Val q u : ℝ)) 2 i j
  · refine ⟨_, le_rfl, hle, ?_⟩
    rw [lambdaF, waveSum]
    refine gridExpand Υ (by positivity) (by positivity) _ _ ?_ ?_
    · intro z hz
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
      constructor <;> intro he <;> simp [he] at hz
    · intro i j
      simpa only [Int.cast_natCast, Int.cast_one, one_mul] using
        gridPhase f Υ hX u β (n / (q0Val q u : ℝ)) (m / (q0Val q u : ℝ)) 1 i j

private theorem scaleU (P : CircleParams) {N : ℝ} (hN : 1 ≤ N) :
    1 ≤ P.U N ∧ P.U N ≤ N ^ ((delta - 1) / 200000) ∧ P.U N ≤ N ^ (1 / 100000 : ℝ) := by
  have h0 : 0 < N := by linarith
  have he : P.U N = N ^ ((delta - P.Θ₁) * P.η₀ ^ 2 / 200000) := by
    rw [CircleParams.U, CircleParams.Q₀, paramT, ← Real.rpow_mul h0.le, ← Real.rpow_mul h0.le]
    congr 1
    ring
  have hd := P.Θ₁_lt_delta
  have h1 := P.one_lt_Θ₁
  have ht : P.η₀ ^ 2 ≤ 1 := by nlinarith [P.η₀_pos, P.η₀_lt_one]
  rw [he]
  have hle : (delta - P.Θ₁) * P.η₀ ^ 2 / 200000 ≤ (delta - 1) / 200000 := by nlinarith
  exact ⟨Real.one_le_rpow hN (by have := sub_pos.mpr hd; positivity),
    Real.rpow_le_rpow_of_exponent_le hN hle, Real.rpow_le_rpow_of_exponent_le hN
      (by linarith [delta_lt_two])⟩

private theorem rpowSmall {N e : ℝ} (hN : 1 ≤ N) (he : e ≤ 1) : N ^ e ≤ N :=
  (Real.rpow_le_rpow_of_exponent_le hN he).trans_eq (Real.rpow_one _)

private theorem boundsT (P : CircleParams) {N : ℝ} (hN : 1 ≤ N) :
    1 ≤ P.T₁ N ∧ 1 ≤ P.T₂ N ∧ P.T₁ N ≤ N ∧ P.T₂ N ≤ N := by
  have hc := P.C_pos
  have ht : 1 ≤ paramT N := Real.one_le_rpow hN (by norm_num)
  have h1 : 1 ≤ P.T₁ N := Real.one_le_rpow ht (by positivity)
  have h2 : 1 ≤ P.T₂ N := Real.one_le_rpow h1 hc.le
  have hle : P.T₁ N * P.T₂ N ≤ N := by
    rw [P.T₁_mul_T₂ (by linarith)]
    exact rpowSmall hN (by norm_num)
  exact ⟨h1, h2, by nlinarith, by nlinarith⟩

private theorem entryBound (M : Matrix (Fin 4) (Fin 4) ℤ) (i j : Fin 4) :
    |(M i j : ℝ)| ≤ frobNormInt M := by
  have hsq : ((M i j : ℝ) ^ 2) ≤ frobNormSq (M.map (Int.cast : ℤ → ℝ)) := by
    have hinner : (M i j : ℝ) ^ 2 ≤ ∑ k : Fin 4, (M i k : ℝ) ^ 2 :=
      Finset.single_le_sum (f := fun k : Fin 4 => (M i k : ℝ) ^ 2)
        (fun k _ => sq_nonneg _) (Finset.mem_univ j)
    have houter : (∑ k : Fin 4, (M i k : ℝ) ^ 2) ≤
        ∑ r : Fin 4, ∑ k : Fin 4, (M r k : ℝ) ^ 2 :=
      Finset.single_le_sum (f := fun r : Fin 4 => ∑ k : Fin 4, (M r k : ℝ) ^ 2)
        (fun r _ => Finset.sum_nonneg fun k _ => sq_nonneg _) (Finset.mem_univ i)
    simpa [frobNormSq] using hinner.trans houter
  calc |(M i j : ℝ)| = Real.sqrt ((M i j : ℝ) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (frobNormSq (M.map (Int.cast : ℤ → ℝ))) := Real.sqrt_le_sqrt hsq
    _ = frobNormInt M := rfl

private theorem vectorBound (g : Gamma) (v : Fin 4 → ℤ) {B V : ℝ}
    (hB : frobNormInt g.val.val ≤ B) (hv : ∀ i, |(v i : ℝ)| ≤ V) (i : Fin 4) :
    |(vGamma v g i : ℝ)| ≤ 4 * (B * V) := by
  have h0 : 0 ≤ B := (frobNorm_nonneg _).trans hB
  rw [vGamma, Matrix.mulVec, dotProduct, Int.cast_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_card_nsmul _ _ (B * V) ?_).trans_eq (by simp [nsmul_eq_mul])
  intro j _
  rw [Int.cast_mul, abs_mul]
  exact mul_le_mul ((entryBound _ _ _).trans hB) (hv _) (abs_nonneg _) h0

private theorem formSize (v : Fin 4 → ℤ) (P : CircleParams) :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 1 ≤ N → ∀ p ∈ familyPairs v P N,
      let F := tag v p
      |(F.shift : ℝ)| ≤ K * paramT N ∧ |(F.form.A : ℝ)| ≤ K * paramT N ∧
      |(F.form.B : ℝ)| ≤ K * paramT N ∧ |(F.form.C : ℝ)| ≤ K * paramT N := by
  let V := ∑ i, |(v i : ℝ)|
  have hv : ∀ i, |(v i : ℝ)| ≤ V :=
    fun i => single_le_sum (f := fun j => |(v j : ℝ)|) (fun _ _ => abs_nonneg _) (mem_univ i)
  have hV : 0 ≤ V := (abs_nonneg _).trans (hv 0)
  refine ⟨256 * V + 1, by positivity, fun N hN p hp => ?_⟩
  have ht : 1 ≤ paramT N := Real.one_le_rpow (by exact_mod_cast hN) (by norm_num)
  have ho := mem_familyPairs.mp hp
  let γ := p.1 * p.2
  have hv' (i : Fin 4) : |(vGamma v γ i : ℝ)| ≤ 64 * V * paramT N := by
    have hb := vectorBound p.1 (vGamma v p.2) ho.2.1.2.le
      (vectorBound p.2 v ho.2.2.1.2.le hv) i
    rw [vGamma, vGamma, Matrix.mulVec_mulVec] at hb
    refine hb.trans_eq ?_
    rw [← P.T₁_mul_T₂ (Nat.cast_nonneg N), CircleParams.T₂]
    ring
  have h0 := abs_le.mp (hv' 0)
  have h1 := abs_le.mp (hv' 1)
  have h2 := abs_le.mp (hv' 2)
  have h3 := abs_le.mp (hv' 3)
  have hb : |(BGamma v γ : ℝ)| ≤ 64 * V * paramT N * 2 + 1 := by
    have h : (2 : ℤ) * BGamma v γ ≤ vGamma v γ 0 + vGamma v γ 1 - vGamma v γ 2 + vGamma v γ 3 ∧
        vGamma v γ 0 + vGamma v γ 1 - vGamma v γ 2 + vGamma v γ 3 ≤ 2 * BGamma v γ + 1 := by
      simp only [BGamma, aGamma, bGamma, cGamma, dGamma]
      omega
    have hr : (2 : ℝ) * BGamma v γ ≤ (vGamma v γ 0 : ℝ) + vGamma v γ 1 - vGamma v γ 2 + vGamma v γ 3 ∧
        (vGamma v γ 0 : ℝ) + vGamma v γ 1 - vGamma v γ 2 + vGamma v γ 3 ≤ 2 * (BGamma v γ : ℝ) + 1 := by
      exact_mod_cast h
    rw [abs_le]
    constructor <;> linarith
  dsimp only [tag, ShiftedQuadForm.ofGamma, BinaryQuadForm.ofGamma, AGamma, CGamma,
    aGamma, bGamma, dGamma]
  simp only [Int.cast_add, abs_le]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [abs_le.mp hb]

-- A coordinate box suffices for the rapidly decreasing error.
private theorem roughCount (v : Fin 4 → ℤ) (P : CircleParams) {N : ℕ} (hN : 5 ≤ N) :
    ((familyPairs v P N).card : ℝ) ≤ (N : ℝ) ^ 64 := by
  classical
  let I := Finset.Icc (-2 * (N : ℤ)) (2 * (N : ℤ))
  have hI : I.card ≤ N ^ 2 := by
    dsimp only [I]
    rw [Int.card_Icc]
    have h : 4 * N + 1 ≤ N ^ 2 := by nlinarith
    omega
  have ht := boundsT P (show 1 ≤ (N : ℝ) by exact_mod_cast (show 1 ≤ N by omega))
  have hm (g : Gamma) (hg : frobNormInt g.val.val ≤ 2 * N) (i j : Fin 4) :
      g.val.val i j ∈ I := by
    have hr := abs_le.mp ((entryBound _ i j).trans hg)
    dsimp only [I]
    rw [mem_Icc]
    exact_mod_cast hr
  let E := Fin 4 → Fin 4 → ↥I
  let e : ↥(familyPairs v P N) → E × E := fun p =>
    (fun i j => ⟨p.val.1.val.val i j, hm _ ((mem_familyPairs.mp p.property).2.1.2.le.trans
      (mul_le_mul_of_nonneg_left ht.2.2.1 (by norm_num))) i j⟩,
     fun i j => ⟨p.val.2.val.val i j, hm _ ((mem_familyPairs.mp p.property).2.2.1.2.le.trans
      (mul_le_mul_of_nonneg_left ht.2.2.2 (by norm_num))) i j⟩)
  have hi : Function.Injective e := by
    intro p r h
    apply Subtype.ext
    apply Prod.ext
    · exact Subtype.ext (Units.ext (Matrix.ext fun i j => congrArg
        (fun z : E × E => (z.1 i j).val) h))
    · exact Subtype.ext (Units.ext (Matrix.ext fun i j => congrArg
        (fun z : E × E => (z.2 i j).val) h))
  have h := Fintype.card_le_of_injective e hi
  simp only [E, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] at h
  have hr : (familyPairs v P N).card ≤ N ^ 64 :=
    h.trans (le_trans (b := ((N ^ 2) ^ 4) ^ 4 * ((N ^ 2) ^ 4) ^ 4) (by gcongr) (by ring_nf; exact le_rfl))
  exact_mod_cast hr

private theorem denomBounds {N Q : ℝ} (hN : 1 ≤ N) (hQ : paramX N ≤ Q)
    {q : ℕ} (hq : q ∈ Ico ⌈Q⌉₊ ⌈2 * Q⌉₊) :
    1 ≤ q ∧ Q ≤ q ∧ (q : ℝ) < 2 * Q := by
  have h1 : 1 ≤ paramX N := Real.one_le_rpow hN (by norm_num)
  have hl := (Nat.le_ceil Q).trans (Nat.cast_le.mpr (mem_Ico.mp hq).1)
  exact ⟨by exact_mod_cast (h1.trans (hQ.trans hl)), hl, Nat.lt_ceil.mp (mem_Ico.mp hq).2⟩

private theorem threshold {e D H : ℝ} (hH : 0 < H)
    (P : CircleParams) (k : ℕ) (hk : 161 ≤ e * k) :
    ∃ N₀ : ℕ, 5 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      2 * P.U N / paramX N ≤ H ∧ D / ((N : ℝ) ^ e) ^ k ≤ 1 / (N : ℝ) ^ 160 := by
  have ht := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨N₀, h₀⟩ := Filter.eventually_atTop.1 (ht.eventually (Filter.eventually_ge_atTop (2 / H)))
  refine ⟨max 5 (max N₀ ⌈D⌉₊), le_max_left _ _, fun N hn => ?_⟩
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have h0 : (0 : ℝ) < N := by linarith
  constructor
  · have hX : 0 < paramX N := Real.rpow_pos_of_pos h0 _
    have ht' : 2 / H ≤ (N : ℝ) ^ (1 / 4 : ℝ) := h₀ N (by omega)
    rw [div_le_iff₀ hX]
    calc
      _ ≤ ((N : ℝ) ^ (1 / 4 : ℝ) * H) * (N : ℝ) ^ (1 / 100000 : ℝ) :=
        mul_le_mul ((div_le_iff₀ hH).mp ht') (scaleU P hN).2.2
          (by linarith [(scaleU P hN).1]) (by positivity)
      _ ≤ _ := by
        rw [mul_comm _ H, mul_assoc, ← Real.rpow_add h0]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN (by norm_num)) hH.le
  · rw [← Real.rpow_mul_natCast h0.le, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have hd : D ≤ (N : ℝ) := (Nat.le_ceil D).trans (Nat.cast_le.mpr (by omega))
    refine (mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ (N : ℝ) ^ 160)).trans ?_
    rw [← pow_succ', ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hN (by norm_num; exact hk)

private theorem farFreq {N Q e : ℝ} (P : CircleParams) (hN : 1 ≤ N)
    (hQ : paramX N ≤ Q) {q u : ℕ} (hq : q ∈ Ico ⌈Q⌉₊ ⌈2 * Q⌉₊)
    (hu : u ∈ Ico 1 ⌈P.U N⌉₊) {n : ℤ} (hn : n ∈ symRes (q0Val q u))
    (hout : n ∉ symBox (boxCutoff e P N Q)) {h : ℝ} (hh : h ≤ 2 * u / paramX N) :
    N ^ e * h ≤ ‖eChar (n / (q0Val q u : ℝ)) - 1‖ := by
  obtain ⟨h1, _, h2⟩ := denomBounds hN hQ hq
  have hq0 : (0 : ℝ) < q0Val q u := by exact_mod_cast q0Val_pos h1
  have h0 : 0 < N := by linarith
  have hX : 0 < paramX N := Real.rpow_pos_of_pos h0 _
  have hq' : (q0Val q u : ℝ) ≤ 2 * Q :=
    (Nat.cast_le.mpr (Nat.div_le_self q _)).trans h2.le
  have hu' := Nat.lt_ceil.mp (mem_Ico.mp hu).2
  have hn' : N ^ e * P.U N * Q / paramX N ≤ |(n : ℝ)| := by
    refine (Nat.le_ceil _).trans ?_
    rw [mem_symBox_iff, ← abs_lt] at hout
    exact_mod_cast (le_of_not_gt hout)
  refine le_trans ?_ (charLower (ξ := n / (q0Val q u : ℝ)) ?_)
  · rw [abs_div, abs_of_pos hq0, ← mul_div_assoc, le_div_iff₀ hq0]
    refine le_trans (b := N ^ e * (2 * P.U N / paramX N) * (2 * Q)) ?_ ?_
    · have hU := (scaleU P hN).1
      have hp : 0 < P.U N := by linarith
      exact mul_le_mul (mul_le_mul_of_nonneg_left
        (hh.trans (div_le_div_of_nonneg_right (by linarith) hX.le)) (by positivity)) hq'
          hq0.le (by positivity)
    · convert mul_le_mul_of_nonneg_left hn' (show (0 : ℝ) ≤ 4 by norm_num) using 1
      ring
  · rw [abs_div, abs_of_pos hq0, div_le_iff₀ hq0]
    linarith [abs_le_half_of_mem_symRes hn]

private theorem betaCoeff {N Q β K : ℝ} (hN : 1 ≤ N) (hQ : paramX N ≤ Q)
    {q : ℕ} (hq : q ∈ Ico ⌈Q⌉₊ ⌈2 * Q⌉₊)
    (hb : |β| < 1 / (q * paramM N)) {A : ℤ} (hA : |(A : ℝ)| ≤ K * paramT N) :
    |β * paramX N ^ 2 * (A : ℝ)| ≤ K := by
  have h0 : 0 < N := by linarith
  have hX : 0 < paramX N := Real.rpow_pos_of_pos h0 _
  have hT : 0 < paramT N := Real.rpow_pos_of_pos h0 _
  have hq' := hQ.trans (denomBounds hN hQ hq).2.1
  have hle : |β| ≤ 1 / (paramX N * paramM N) := hb.le.trans
    (one_div_le_one_div_of_le (by rw [paramM]; positivity)
      (mul_le_mul_of_nonneg_right hq' (by rw [paramM]; positivity)))
  rw [abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos hX)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right hle (sq_nonneg _)) hA (abs_nonneg _)
    (by rw [paramM]; positivity)).trans_eq ?_
  rw [paramM]
  field_simp

private def LambdaBound (v : Fin 4 → ℤ) (Υ : SmoothWeight) (P : CircleParams)
    (N Q : ℝ) (L : ℕ) : Prop :=
  ∀ u ∈ Ico 1 ⌈P.U N⌉₊, ∀ q ∈ Ico ⌈Q⌉₊ ⌈2 * Q⌉₊, ∀ p ∈ familyPairs v P N,
    ∀ n ∈ symRes (q0Val q u), ∀ m ∈ symRes (q0Val q u), ∀ β : ℝ, |β| < 1 / (q * paramM N) →
      let Z := ‖lambdaEff (tag v p).form Υ (paramX N) β q u n m‖
      let B := 4 * paramX N ^ 2 / (u : ℝ) ^ 2
      Z ≤ B ∧ (¬ (n ∈ symBox L ∧ m ∈ symBox L) → Z ≤ B * (1 / N ^ 160))

-- The weight-dependent constant is absorbed by one power of N. The
-- remaining 160 powers cover the N^128 ordered pairs of family elements,
-- four residue indices, the two outer sums, and all scale factors.
private theorem lambdaControl (v : Fin 4 → ℤ) (Υ : SmoothWeight) (P : CircleParams)
    (e : ℝ) (he : 0 < e) : ∃ N₀ : ℕ, 5 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ Q : ℝ, paramX N ≤ Q → LambdaBound v Υ P N Q (boxCutoff e P N Q) := by
  obtain ⟨K, _, hK⟩ := formSize v P
  let k := ⌈161 / e⌉₊
  have hk : 161 ≤ e * k := by
    rw [mul_comm]
    exact (div_le_iff₀ he).mp (Nat.le_ceil _)
  obtain ⟨D, H, hD, hH, hw⟩ := waveEstimate Υ K k
  obtain ⟨N₀, h₀, hth⟩ := threshold (D := D) hH P k hk
  refine ⟨N₀, h₀, fun N hn Q hQ u hu q hq p hp n hn' m hm β hb => ?_⟩
  have h1 : 1 ≤ N := by omega
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast h1
  have h0 : (0 : ℝ) < N := by linarith
  have hX : 0 < paramX N := Real.rpow_pos_of_pos h0 _
  have hu' := (mem_Ico.mp hu).1
  have hu0 : (0 : ℝ) < u := by exact_mod_cast hu'
  obtain ⟨h, hl, hr, heq⟩ := lambdaGrid (tag v p).form Υ hX β q u hu' n m
  have hl0 : 0 < u / paramX N := by positivity
  have hh := hl0.trans_le hl
  have huH := (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.lt_ceil.mp (mem_Ico.mp hu).2).le (by norm_num : (0 : ℝ) ≤ 2))
    hX.le).trans (hth N hn).1
  have hmesh := hr.trans huH
  obtain ⟨_, hA, hB, hC⟩ := hK N h1 p hp
  have hA' := betaCoeff hN hQ hq hb hA
  have hC' := betaCoeff hN hQ hq hb hC
  have hB' := mul_le_mul_of_nonneg_left (betaCoeff hN hQ hq hb hB) (by norm_num : (0 : ℝ) ≤ 2)
  rw [← abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hB'
  rw [← abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hB'
  have hfac : 4 / (h * (u / paramX N)) ≤ 4 * paramX N ^ 2 / (u : ℝ) ^ 2 := by
    refine (div_le_div_of_nonneg_left (by norm_num) (mul_pos hl0 hl0)
      (mul_le_mul_of_nonneg_right hl hl0.le)).trans_eq ?_
    field_simp
  have hR : 0 < (N : ℝ) ^ e := by positivity
  dsimp only
  rw [heq]
  refine ⟨(hw _ _ _ _ _ _ _ _ hh hmesh hl0 (hl.trans hmesh) hA' hB' hR).1.trans hfac, fun hout => ?_⟩
  refine le_trans ?_ (mul_le_mul hfac (hth N hn).2 (by positivity) (by positivity))
  by_cases hnn : n ∈ symBox (boxCutoff e P N Q)
  · rw [waveSwap, mul_comm h]
    exact (hw _ _ _ _ _ _ _ _ hl0 (hl.trans hmesh) hh hmesh hC' hB' hR).2
      (farFreq P hN hQ hq hu hm (fun h => hout ⟨hnn, h⟩) (hl.trans hr))
  · exact (hw _ _ _ _ _ _ _ _ hh hmesh hl0 (hl.trans hmesh) hA' hB' hR).2
      (farFreq P hN hQ hq hu hn' hnn hr)

private theorem sfSmall (f : BinaryQuadForm) {d : ℕ} (hd : 1 ≤ d) (r n m : ℤ) :
    ‖Sf f d r n m‖ ≤ 1 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [Sf, norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
  refine le_trans (mul_le_mul_of_nonneg_left
    (sum_le_sum (fun i _ => norm_sum_le _ _)) (by positivity)) ?_
  simp only [eqChar, charNorm, sum_const, card_range, nsmul_eq_mul]
  field_simp
  exact le_rfl

private theorem sfEffSmall (f : BinaryQuadForm) {q u : ℕ} (hq : 1 ≤ q) (r n m : ℤ) :
    ‖SfEff f q u r n m‖ ≤ 1 := by
  have hs := sfSmall f (q0Val_pos (u := u) hq)
  simp only [SfEff]
  split
  · apply hs
  split
  · apply hs
  rw [norm_mul, norm_div, norm_one, Complex.norm_ofNat]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans ?_
  exact (mul_le_mul_of_nonneg_left (add_le_add (hs _ _ _) (hs _ _ _)) (by positivity)).trans
    (by norm_num)

private theorem sEffSmall {q u : ℕ} (hq : 1 ≤ q) (hu : 1 ≤ u)
    (F G : ShiftedQuadForm) (n m n' m' : ℤ) :
    ‖SsumEff q u F G n m n' m'‖ ≤ q := by
  rw [SsumEff_eq_sum_SfEff _ _ hq hu]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (1 : ℝ) ?_).trans ?_)
  · intro r _
    rw [norm_mul, norm_mul, Complex.norm_conj, eqChar, charNorm, mul_one]
    exact (mul_le_mul (sfEffSmall _ hq _ _ _) (sfEffSmall _ hq _ _ _)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  · rw [nsmul_eq_mul, mul_one]
    exact Nat.cast_le.mpr ((card_filter_le _ _).trans (card_range q).le)

private theorem archBound {v : Fin 4 → ℤ} {Υ : SmoothWeight} {P : CircleParams} {N Q : ℝ}
    {L : ℕ} (hb : LambdaBound v Υ P N Q L) (hN : 1 ≤ N) (hQ : paramX N ≤ Q)
    {u q : ℕ} (hu : u ∈ Ico 1 ⌈P.U N⌉₊) (hq : q ∈ Ico ⌈Q⌉₊ ⌈2 * Q⌉₊)
    {p p' : Gamma × Gamma} (hp : p ∈ familyPairs v P N) (hp' : p' ∈ familyPairs v P N)
    {n m n' m' : ℤ} (hn : n ∈ symRes (q0Val q u)) (hm : m ∈ symRes (q0Val q u))
    (hn' : n' ∈ symRes (q0Val q u)) (hm' : m' ∈ symRes (q0Val q u))
    {E : ℝ} (hE : E = 1 ∨ (¬ ((n ∈ symBox L ∧ m ∈ symBox L) ∧
      (n' ∈ symBox L ∧ m' ∈ symBox L))) ∧ E = 1 / N ^ 160) :
    ‖archIntegral Υ N q u (tag v p) (tag v p') n m n' m'‖ ≤
      32 * (paramX N ^ 3 / (Q * paramT N)) * (1 / (u : ℝ) ^ 4) * E := by
  have h0 : 0 < N := by linarith
  have hX : 0 < paramX N := Real.rpow_pos_of_pos h0 _
  have hT : 0 < paramT N := Real.rpow_pos_of_pos h0 _
  have hM : 0 < paramM N := mul_pos hX hT
  have hQ0 := hX.trans_le hQ
  have hqQ := (denomBounds hN hQ hq).2.1
  have hq0 := hQ0.trans_le hqQ
  have hu0 : (0 : ℝ) < u := by exact_mod_cast (mem_Ico.mp hu).1
  have hE0 : 0 ≤ E := by rcases hE with rfl | ⟨_, rfl⟩ <;> positivity
  let B := 4 * paramX N ^ 2 / (u : ℝ) ^ 2
  let r := 1 / (q * paramM N)
  have hr : 0 < r := by dsimp [r]; positivity
  have hv : MeasureTheory.volume {β : ℝ | |β| < r} = ENNReal.ofReal (2 * r) := by
    rw [show {β : ℝ | |β| < r} = Set.Ioo (-r) r by ext x; simp only [Set.mem_ofPred_eq, Set.mem_Ioo, abs_lt],
      Real.volume_Ioo, show r - -r = 2 * r by ring]
  rw [archIntegral]
  refine (MeasureTheory.norm_setIntegral_le_of_norm_le_const (C := B * B * E)
    (by rw [hv]; exact ENNReal.ofReal_lt_top) ?_).trans ?_
  · intro β hβ
    have hs := hb u hu q hq p hp n hn m hm β hβ
    have hs' := hb u hu q hq p' hp' n' hn' m' hm' β hβ
    rw [norm_mul, norm_mul, Complex.norm_conj, charNorm, mul_one]
    have hB : 0 ≤ B := by dsimp [B]; positivity
    rcases hE with rfl | ⟨hne, rfl⟩
    · rw [mul_one]
      exact mul_le_mul hs.1 hs'.1 (norm_nonneg _) hB
    · by_cases he : n ∈ symBox L ∧ m ∈ symBox L
      · rw [mul_assoc]
        exact mul_le_mul hs.1 (hs'.2 fun h => hne ⟨he, h⟩) (norm_nonneg _) hB
      · rw [mul_right_comm]
        exact mul_le_mul (hs.2 he) hs'.1 (norm_nonneg _) (by positivity)
  · rw [MeasureTheory.measureReal_def, hv, ENNReal.toReal_ofReal (by positivity)]
    have hle : r ≤ 1 / (Q * paramM N) := one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_right hqQ hM.le)
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 2))
      (by dsimp [B]; positivity)).trans_eq ?_
    dsimp only [B, paramM]
    field_simp
    ring

private theorem coarseScale {N Q : ℝ} (hN : 5 ≤ N) (hQ : paramX N ≤ Q) (hM : Q < paramM N) :
    0 < paramX N ^ 3 / (Q * paramT N) ∧ paramX N ^ 3 / (Q * paramT N) ≤ N ^ 3 ∧
    2 * Q + 1 ≤ N ^ 2 := by
  have h1 : 1 ≤ N := by linarith
  have hX : 1 ≤ paramX N := Real.one_le_rpow h1 (by norm_num)
  have ht : 1 ≤ paramT N := Real.one_le_rpow h1 (by norm_num)
  have hq := hX.trans hQ
  have hx : paramX N ≤ N := rpowSmall h1 (by norm_num)
  have hm : paramM N ≤ N := by
    rw [paramM, paramX, paramT, ← Real.rpow_add (by linarith)]
    exact rpowSmall h1 (by norm_num)
  have h0 : 0 < paramX N := by linarith
  have ht0 : 0 < paramT N := by linarith
  have hq0 : 0 < Q := by linarith
  exact ⟨by positivity, (div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le hq ht)).trans
    (pow_le_pow_left₀ h0.le hx 3), by nlinarith⟩

private def quad (S : Finset ℤ) := (S ×ˢ S) ×ˢ (S ×ˢ S)

private theorem sumCut {α : Type} (A B : Finset α) (f : α → ℂ) (g : α → ℝ)
    (hg : ∀ z, 0 ≤ g z) {E : ℝ} (hE : 0 ≤ E)
    (hin : ∀ z ∈ A, z ∈ B → ‖f z‖ ≤ g z)
    (hout : ∀ z ∈ A, z ∉ B → ‖f z‖ ≤ E) :
    ‖∑ z ∈ A, f z‖ ≤ (∑ z ∈ B, g z) + A.card * E := by
  classical
  have hle : (∑ z ∈ A, if z ∈ B then g z else 0) ≤ ∑ z ∈ B, g z := by
    rw [← sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (fun z hz => (mem_filter.mp hz).2) (fun z _ _ => hg z)
  refine (norm_sum_le _ _).trans (le_trans ?_ (add_le_add_left hle _))
  rw [← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
  refine sum_le_sum fun z hz => ?_
  split
  · exact (hin z hz ‹_›).trans (le_add_of_nonneg_right hE)
  · rw [zero_add]
    exact hout z hz ‹_›

private theorem sumError {α : Type} (s : Finset α) {c E : ℝ} (hc : (s.card : ℝ) ≤ c) (hE : 0 ≤ E)
    (f : α → ℂ) (g : α → ℝ) (hb : ∀ i ∈ s, ‖f i‖ ≤ g i + E) :
    ‖∑ i ∈ s, f i‖ ≤ (∑ i ∈ s, g i) + c * E := by
  refine (norm_sum_le _ _).trans ((sum_le_sum hb).trans ?_)
  rw [sum_add_distrib, sum_const, nsmul_eq_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hc hE)

private theorem residueCount {N : ℝ} {q : ℕ} (u : ℕ) (hq : (q : ℝ) ≤ N ^ 2) :
    ((quad (symRes (q0Val q u))).card : ℝ) ≤ N ^ 8 := by
  have hd : (q0Val q u : ℝ) ≤ N ^ 2 := (Nat.cast_le.mpr (Nat.div_le_self q _)).trans hq
  simp only [quad, card_product, card_symRes, Nat.cast_mul]
  rw [show N ^ 8 = N ^ 2 * N ^ 2 * (N ^ 2 * N ^ 2) by ring]
  gcongr

private theorem frequencyCut {v : Fin 4 → ℤ} {Υ : SmoothWeight} {P : CircleParams} {N Q : ℝ}
    {L : ℕ} (hb : LambdaBound v Υ P N Q L) (hN : 5 ≤ N) (hQ : paramX N ≤ Q) (hM : Q < paramM N)
    {u q : ℕ} (hu : u ∈ Ico 1 ⌈P.U N⌉₊) (hq : q ∈ Ico ⌈Q⌉₊ ⌈2 * Q⌉₊)
    {p p' : Gamma × Gamma} (hp : p ∈ familyPairs v P N) (hp' : p' ∈ familyPairs v P N)
    (pred : ℤ → ℤ → ℤ → ℤ → Prop) [∀ i j k l, Decidable (pred i j k l)] :
    ‖∑ n ∈ symRes (q0Val q u), ∑ m ∈ symRes (q0Val q u),
      ∑ n' ∈ symRes (q0Val q u), ∑ m' ∈ symRes (q0Val q u),
      if pred n m n' m' then SsumEff q u (tag v p) (tag v p') n m n' m' *
        archIntegral Υ N q u (tag v p) (tag v p') n m n' m' else 0‖ ≤
      32 * (paramX N ^ 3 / (Q * paramT N)) * (1 / (u : ℝ) ^ 4) *
        (∑ n ∈ symBox L, ∑ m ∈ symBox L, ∑ n' ∈ symBox L, ∑ m' ∈ symBox L,
          if pred n m n' m' then ‖SsumEff q u (tag v p) (tag v p') n m n' m'‖ else 0) +
        N ^ 8 * (32 * N ^ 5 * (1 / N ^ 160)) := by
  let c := 32 * (paramX N ^ 3 / (Q * paramT N)) * (1 / (u : ℝ) ^ 4)
  let S := SsumEff q u (tag v p) (tag v p')
  let I := archIntegral Υ N q u (tag v p) (tag v p')
  let f := fun z : (ℤ × ℤ) × ℤ × ℤ => if pred z.1.1 z.1.2 z.2.1 z.2.2 then
    S z.1.1 z.1.2 z.2.1 z.2.2 * I z.1.1 z.1.2 z.2.1 z.2.2 else 0
  let g := fun z : (ℤ × ℤ) × ℤ × ℤ => c * (if pred z.1.1 z.1.2 z.2.1 z.2.2 then
    ‖S z.1.1 z.1.2 z.2.1 z.2.2‖ else 0)
  obtain ⟨hc, hc', hqq⟩ := coarseScale hN hQ hM
  have h0 : 0 < N := by linarith
  have h1 : 1 ≤ N := by linarith
  have hu1 : (1 : ℝ) ≤ u := by exact_mod_cast (mem_Ico.mp hu).1
  have hc0 : 0 ≤ c := by dsimp [c]; positivity
  have hg : ∀ z, 0 ≤ g z := fun z => mul_nonneg hc0 (by split <;> positivity)
  have hq2 : (q : ℝ) ≤ N ^ 2 := by linarith [(denomBounds h1 hQ hq).2.2]
  have hcard := residueCount u hq2
  have hcut := sumCut (quad (symRes (q0Val q u))) (quad (symBox L)) f g hg
    (show 0 ≤ 32 * N ^ 5 * (1 / N ^ 160) by positivity)
  suffices hi : ∀ z ∈ quad (symRes (q0Val q u)), z ∈ quad (symBox L) → ‖f z‖ ≤ g z by
    have ho : ∀ z ∈ quad (symRes (q0Val q u)), z ∉ quad (symBox L) →
        ‖f z‖ ≤ 32 * N ^ 5 * (1 / N ^ 160) := by
      rintro ⟨⟨n, m⟩, n', m'⟩ hz hout
      simp only [quad, mem_product] at hz hout
      dsimp only [f]
      split
      · rw [norm_mul]
        have hs := (sEffSmall (denomBounds h1 hQ hq).1 (mem_Ico.mp hu).1
          (tag v p) (tag v p') n m n' m').trans hq2
        have ha := archBound hb h1 hQ hu hq hp hp' hz.1.1 hz.1.2 hz.2.1 hz.2.2
          (Or.inr ⟨hout, rfl⟩)
        have hcl : c ≤ 32 * N ^ 3 := by
          have h4 : 1 / (u : ℝ) ^ 4 ≤ 1 := div_le_self zero_le_one (one_le_pow₀ hu1)
          exact (mul_le_of_le_one_right (by positivity) h4).trans
            (mul_le_mul_of_nonneg_left hc' (by norm_num))
        exact (mul_le_mul hs (ha.trans (mul_le_mul_of_nonneg_right hcl (by positivity)))
          (norm_nonneg _) (sq_nonneg _)).trans_eq (by ring)
      · rw [norm_zero]; positivity
    have hfinal := (hcut hi ho).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hcard (by positivity)))
    simpa only [quad, sum_product, f, g, ← mul_sum, S, I, c] using hfinal
  rintro ⟨⟨n, m⟩, n', m'⟩ hz _
  simp only [quad, mem_product] at hz
  dsimp only [f, g]
  split
  · rw [norm_mul, mul_comm]
    have ha := archBound hb h1 hQ hu hq hp hp' hz.1.1 hz.1.2 hz.2.1 hz.2.2 (Or.inl rfl)
    rw [mul_one] at ha
    exact mul_le_mul_of_nonneg_right ha (norm_nonneg _)
  · simp

private theorem swapFour {α : Type} (s : Finset α) (B : Finset ℤ)
    (f : α → ℤ → ℤ → ℤ → ℤ → ℝ) :
    (∑ n ∈ B, ∑ m ∈ B, ∑ n' ∈ B, ∑ m' ∈ B, ∑ p ∈ s, f p n m n' m') =
      ∑ p ∈ s, ∑ n ∈ B, ∑ m ∈ B, ∑ n' ∈ B, ∑ m' ∈ B, f p n m n' m' := by
  have h := sum_comm (s := s) (t := quad B)
    (f := fun p z => f p z.1.1 z.1.2 z.2.1 z.2.2)
  simpa only [quad, sum_product] using h.symm

open scoped Classical in
private theorem orderRHS (v : Fin 4 → ℤ) (P : CircleParams) (N Q : ℝ) (L : ℕ)
    (pred : ℕ → ℕ → (Gamma × Gamma) → (Gamma × Gamma) → ℤ → ℤ → ℤ → ℤ → Prop) :
    lemma9_1RHS v P N Q L pred =
      P.U N * (paramX N ^ 3 / (Q * paramT N)) *
      ∑ u ∈ Ico 1 ⌈P.U N⌉₊, (1 / (u : ℝ) ^ 4) * ∑ q ∈ Ico ⌈Q⌉₊ ⌈2 * Q⌉₊,
        ∑ p ∈ familyPairs v P N, ∑ p' ∈ familyPairs v P N,
        ∑ n ∈ symBox L, ∑ m ∈ symBox L, ∑ n' ∈ symBox L, ∑ m' ∈ symBox L,
        if pred u q p p' n m n' m' then
          ‖SsumEff q u (tag v p) (tag v p') n m n' m'‖ else 0 := by
  rw [lemma9_1RHS, ← mul_div_assoc]
  congr 1
  refine sum_congr rfl fun u _ => congrArg (_ * ·) (sum_congr rfl fun q _ => ?_)
  rw [swapFour]
  exact sum_congr rfl fun p _ => swapFour _ _ _

private theorem uCount {U : ℝ} (hU : 1 ≤ U) : ((Ico 1 ⌈U⌉₊).card : ℝ) ≤ U := by
  have h : 1 ≤ ⌈U⌉₊ := by exact_mod_cast hU.trans (Nat.le_ceil U)
  rw [Nat.card_Ico, Nat.cast_sub h, Nat.cast_one]
  linarith [Nat.ceil_lt_add_one (show 0 ≤ U by linarith)]

private theorem qCount {Q : ℝ} (hQ : 1 ≤ Q) :
    ((Ico ⌈Q⌉₊ ⌈2 * Q⌉₊).card : ℝ) ≤ 2 * Q := by
  have h : 1 ≤ ⌈Q⌉₊ := by exact_mod_cast hQ.trans (Nat.le_ceil Q)
  exact (Nat.cast_le.mpr (card_le_card (Ico_subset_Ico h le_rfl))).trans
    (uCount (by linarith))

open scoped Classical in
private theorem totalCut {v : Fin 4 → ℤ} {Υ : SmoothWeight} {P : CircleParams} {N : ℕ} {Q : ℝ}
    {L : ℕ} (hb : LambdaBound v Υ P N Q L) (hN : 5 ≤ N) (hQ : paramX N ≤ Q) (hM : Q < paramM N)
    (pred : ℕ → ℕ → (Gamma × Gamma) → (Gamma × Gamma) → ℤ → ℤ → ℤ → ℤ → Prop) :
    IQPart v Υ P N Q pred ≤ 32 * lemma9_1RHS v P N Q L pred + 32 * (N : ℝ) ^ (-(10 : ℝ)) := by
  have h5 : (5 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : (1 : ℝ) ≤ N := by linarith
  have h0 : (0 : ℝ) < N := by linarith
  have hU := (scaleU P h1).1
  have hU0 : 0 ≤ P.U N := by linarith
  have hu := (scaleU P h1).2.2.trans (rpowSmall h1 (by norm_num))
  have hq := (qCount ((Real.one_le_rpow h1 (by norm_num)).trans hQ)).trans
    (show 2 * Q ≤ (N : ℝ) ^ 2 by linarith [(coarseScale h5 hQ hM).2.2])
  have hp := roughCount v P hN
  let E := (N : ℝ) ^ 8 * (32 * (N : ℝ) ^ 5 * (1 / (N : ℝ) ^ 160))
  have he : 0 ≤ E := by dsimp [E]; positivity
  have htail : P.U N * (N * ((N : ℝ) ^ 2 * ((N : ℝ) ^ 64 * ((N : ℝ) ^ 64 * E)))) ≤
      32 * (N : ℝ) ^ (-(10 : ℝ)) := by
    rw [Real.rpow_neg h0.le, Real.rpow_ofNat]
    refine (mul_le_mul_of_nonneg_right hu (by positivity :
      0 ≤ (N : ℝ) * ((N : ℝ) ^ 2 * ((N : ℝ) ^ 64 * ((N : ℝ) ^ 64 * E))))).trans ?_
    dsimp only [E]
    field_simp
    nlinarith [one_le_pow₀ h1 (n := 5)]
  rw [IQPart, IQSum, orderRHS]
  refine le_trans ?_ (add_le_add le_rfl htail)
  rw [← mul_assoc, mul_left_comm (32 : ℝ), mul_assoc (P.U N), ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ hU0
  rw [mul_sum]
  refine sumError _ ((uCount hU).trans hu) (by positivity) _ _ fun u hu' => ?_
  rw [← mul_assoc, mul_sum]
  refine sumError _ hq (by positivity) _ _ fun q hq' => ?_
  rw [mul_sum]
  refine sumError _ hp (by positivity) _ _ fun p hp' => ?_
  rw [mul_sum]
  exact sumError _ hp he _ _ fun p' hp'' => frequencyCut hb h5 hQ hM hu' hq' hp' hp''
    (pred u q p p')

end Truncation

/-- Paper: §9, Lemma 9.1, eq. (9.6), pp. 48–49.
Deviation: E-901. For every slack exponent $\varepsilon_0 > 0$, there exists $C > 0$ (uniform in
$\Upsilon$, $N$, $Q \in [X, M)$, and the selection predicate `Pred`) such that for every smooth
weight $\Upsilon$, all sufficiently large $N$, all $Q \in [X, M)$, and every predicate `Pred`:
$$\mathcal{I}_Q^{(\mathrm{Pred})} \le C \cdot \frac{U X^3}{Q T}
\sum_{1 \le u < U} \frac{1}{u^4} \sum_{Q \le q < 2Q}
\sum_{n, m, n', m' \in \mathrm{symBox}(L)}
\sum_{\mathfrak{f}, \mathfrak{f}' \in \mathfrak{F}} \mathbf{1}_{\mathrm{Pred}}
\|\mathcal{S}_{\mathrm{eff}}\| + C N^{-10},$$
where $L = \lceil N^{\varepsilon_0} U Q / X \rceil$. Requires $X \le Q < M$ so the non-stationary
phase tail over `(symRes q₀)⁴ \ (symBox L)⁴` is bounded uniformly by $O(N^{-10})$, and handles
both even and odd $u$ via `SsumEff`. -/
theorem lemma9_1 (v : Fin 4 → ℤ) (P : Sec3.CircleParams) (ε₀ : ℝ) (hε₀ : 0 < ε₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ Υ : Sec3.SmoothWeight, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        ∀ Q : ℝ, Sec3.paramX N ≤ Q → Q < Sec3.paramM N →
          ∀ Pred : ℕ → ℕ → (Gamma × Gamma) → (Gamma × Gamma) → ℤ → ℤ → ℤ → ℤ → Prop,
            IQPart v Υ P N Q Pred ≤
              C * lemma9_1RHS v P N Q (boxCutoff ε₀ P N Q) Pred + C * (N : ℝ) ^ (-(10 : ℝ)) := by
  refine ⟨32, by norm_num, fun Υ => ?_⟩
  obtain ⟨N₀, h₀, h⟩ := lambdaControl v Υ P ε₀ hε₀
  exact ⟨N₀, by omega, fun N hn Q hQ hM => totalCut (h N hn Q hQ) (h₀.trans hn) hQ hM⟩

/-- Paper: §9, Lemma 9.1, eq. (9.6), pp. 48–49 (standard specialization at $\varepsilon_0 = 10^{-5}$).
Deviation: E-901. Direct specialization of `lemma9_1` to
`L = stdBoxCutoff P N Q = ⌈N^(1/100000) * P.U N * Q / paramX N⌉₊`. -/
theorem lemma9_1_std (v : Fin 4 → ℤ) (P : Sec3.CircleParams) :
    ∃ C : ℝ, 0 < C ∧
      ∀ Υ : Sec3.SmoothWeight, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        ∀ Q : ℝ, Sec3.paramX N ≤ Q → Q < Sec3.paramM N →
          ∀ Pred : ℕ → ℕ → (Gamma × Gamma) → (Gamma × Gamma) → ℤ → ℤ → ℤ → ℤ → Prop,
            IQPart v Υ P N Q Pred ≤
              C * lemma9_1RHS v P N Q (stdBoxCutoff P N Q) Pred + C * (N : ℝ) ^ (-(10 : ℝ)) :=
  lemma9_1 v P ((1 : ℝ) / 100000) (by norm_num)

/-! ### 3. Propositions 9.2, 9.3, 9.4 (eqs. 9.7–9.12, pp. 49–51) -/

/-- Paper: §9, eq. (9.8), p. 49.
Exponent identity $X^{-1/4} T^5 = N^{-59/800}$ under eq. (3.1) ($T = N^{1/100}$, $X = N^{99/200}$). -/
theorem prop9_2_exponent {N : ℝ} (hN : 0 ≤ N) :
    Sec3.paramX N ^ (-(1 / 4 : ℝ)) * Sec3.paramT N ^ (5 : ℝ) = N ^ (-(59 / 800 : ℝ)) := by
  rcases hN.eq_or_lt with rfl | hNpos
  · simp [Sec3.paramX, Sec3.paramT]
  · simp only [Sec3.paramX, Sec3.paramT]
    rw [← Real.rpow_mul (le_of_lt hNpos), ← Real.rpow_mul (le_of_lt hNpos),
      ← Real.rpow_add hNpos]
    congr 1
    norm_num

section FamilyEstimate

open Sec2 Sec3 Sec4 Sec5b Finset

-- A small loss in the exponent is harmless here. This gives the count directly
-- from convergence above the critical exponent, without a ball asymptotic.
private theorem entryProduct {A B : Matrix (Fin 4) (Fin 4) ℝ} {a b : ℝ}
    (ha : ∀ i j, |A i j| ≤ a) (hb : ∀ i j, |B i j| ≤ b) (i j : Fin 4) :
    |(A * B) i j| ≤ 4 * (a * b) := by
  rw [Matrix.mul_apply]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (a * b) ?_).trans_eq
    (by simp [nsmul_eq_mul]))
  intro l _
  rw [abs_mul]
  exact mul_le_mul (ha _ _) (hb _ _) (abs_nonneg _) ((abs_nonneg _).trans (ha i l))

private theorem liftDist {γ : Gamma} {g : Matrix.SpecialLinearGroup (Fin 2) ℂ}
    (hg : iota g = γ.val.val.map (Int.cast : ℤ → ℝ)) {T : ℝ}
    (hγ : frobNormInt γ.val.val < 2 * T) : hypDistOrigin g ≤ Real.log (384 * T) := by
  have he : iota0 g = KConj * (γ.val.val.map (Int.cast : ℤ → ℝ)) * KConjInv := by
    rw [← hg, iota_def, inv_KConj, ← Matrix.mul_assoc, ← Matrix.mul_assoc, KConj_mul_KConjInv,
      Matrix.one_mul, Matrix.mul_assoc, KConj_mul_KConjInv, Matrix.mul_one]
  have hK : ∀ i j, |KConj i j| ≤ 3 := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [KConj]
  have hI : ∀ i j, |KConjInv i j| ≤ 1 := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [KConjInv]
  have hb : ∀ i j, |iota0 g i j| ≤ 4 * (4 * (3 * (2 * T)) * 1) := by
    rw [he]
    exact entryProduct (entryProduct hK (fun i j => (entryBound γ.val.val i j).trans hγ.le)) hI
  have hf : frobNormSL2CSq g =
      iota0 g 0 0 - iota0 g 0 3 - iota0 g 3 0 + iota0 g 3 3 := by
    simp [frobNormSL2CSq, Fin.sum_univ_two, Complex.normSq_apply, iota0, iota0Formula]
    ring
  have hle : frobNormSL2CSq g ≤ 384 * T := by
    linarith [abs_le.mp (hb 0 0), abs_le.mp (hb 0 3), abs_le.mp (hb 3 0), abs_le.mp (hb 3 3)]
  have h2 := two_le_frobNormSL2CSq g
  have hs : Real.sqrt (frobNormSL2CSq g ^ 2 - 4) ≤ frobNormSL2CSq g :=
    Real.sqrt_le_iff.mpr ⟨by linarith, by linarith⟩
  exact Real.log_le_log (by linarith [Real.sqrt_nonneg (frobNormSL2CSq g ^ 2 - 4)] :
    0 < (frobNormSL2CSq g + Real.sqrt (frobNormSL2CSq g ^ 2 - 4)) / 2) (by linarith)

private theorem chooseLifts :
    ∃ G : Gamma → ↥GammaTilde, (∀ γ, iota (G γ).val = γ.val.val.map (Int.cast : ℤ → ℝ)) ∧
      Function.Injective G := by
  have he (γ : Gamma) : ∃ g : ↥GammaTilde, iota g.val = γ.val.val.map (Int.cast : ℤ → ℝ) := by
    obtain ⟨g, h, hg⟩ := iota_lift γ
    exact ⟨⟨g, h⟩, hg⟩
  let G := fun γ => (he γ).choose
  refine ⟨G, fun γ => (he γ).choose_spec, fun γ γ' heq => ?_⟩
  have hm := (he γ).choose_spec.symm.trans
    ((congrArg (fun g : ↥GammaTilde => iota g.val) heq).trans (he γ').choose_spec)
  refine Subtype.ext (Units.ext (Matrix.ext fun i j => ?_))
  have hij := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M i j) hm
  simpa only [Matrix.map_apply, Int.cast_inj] using hij

private theorem spinSeries (e : ℝ) (he : 0 < e) :
    ∃ s : ℝ, 0 ≤ s ∧ s < delta + e ∧ ∃ w : Gamma → ℝ, Summable w ∧ (∀ γ, 0 ≤ w γ) ∧
      ∀ (T : ℝ), 1 ≤ T → ∀ γ : Gamma, frobNormInt γ.val.val < 2 * T →
        1 ≤ w γ * (384 * T) ^ s := by
  let S := {s : ℝ | 0 ≤ s ∧ Summable (fun g : GammaTilde => Real.exp (-s * hypDistOrigin g.val))}
  have hd : delta = sInf S := rfl
  have hne : S.Nonempty := by
    by_contra hn
    rw [Set.not_nonempty_iff_eq_empty.mp hn, Real.sInf_empty] at hd
    linarith [one_lt_delta]
  obtain ⟨s, ⟨hs, hg⟩, he'⟩ := exists_lt_of_csInf_lt hne (show sInf S < delta + e by linarith)
  obtain ⟨G, hG, hi⟩ := chooseLifts
  refine ⟨s, hs, he', fun γ => Real.exp (-s * hypDistOrigin (G γ).val), hg.comp_injective hi,
    fun γ => (Real.exp_pos _).le, fun T hT γ hγ => ?_⟩
  rw [Real.rpow_def_of_pos (by linarith : 0 < 384 * T), ← Real.exp_add, Real.one_le_exp_iff]
  nlinarith [liftDist (hG γ) hγ]

private theorem familyEstimate (v : Fin 4 → ℤ) (P : CircleParams) (e : ℝ) (he : 0 < e) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℝ, 1 ≤ N →
      ((familyPairs v P N).card : ℝ) ≤ C * N ^ ((delta + e) / 100) := by
  obtain ⟨s, _, hse, w, hw, h0, hb⟩ := spinSeries e he
  let W := fun p : Gamma × Gamma => w p.1 * w p.2
  have hW : Summable W := hw.mul_of_nonneg hw h0 h0
  have hW0 : ∀ p, 0 ≤ W p := fun _ => mul_nonneg (h0 _) (h0 _)
  let D := (∑' p, W p) + 1
  have hD : 0 < D := add_pos_of_nonneg_of_pos (tsum_nonneg hW0) one_pos
  refine ⟨D * (384 * 384 : ℝ) ^ s, by positivity, fun N hN => ?_⟩
  obtain ⟨h1, h2, _, _⟩ := boundsT P hN
  have hN0 : 0 < N := by linarith
  have ht : 0 < paramT N := Real.rpow_pos_of_pos hN0 _
  have hl : ∀ p ∈ familyPairs v P N, 1 ≤ W p * (384 * 384 * paramT N) ^ s := by
    intro p hp
    have ho := mem_familyPairs.mp hp
    have h := one_le_mul_of_one_le_of_one_le (hb _ h1 p.1 ho.2.1.2) (hb _ h2 p.2 ho.2.2.1.2)
    rw [mul_mul_mul_comm, ← Real.mul_rpow (by positivity) (by positivity), mul_mul_mul_comm
      (384 : ℝ), P.T₁_mul_T₂ hN0.le] at h
    exact h
  have hh := sum_le_sum hl
  rw [sum_const, nsmul_eq_mul, mul_one, ← sum_mul] at hh
  refine hh.trans ((mul_le_mul_of_nonneg_right
    ((hW.sum_le_tsum _ (fun p _ => hW0 p)).trans (show (∑' p, W p) ≤ D by dsimp [D]; linarith))
    (by positivity)).trans ?_)
  rw [Real.mul_rpow (by norm_num) ht.le, ← mul_assoc, paramT, ← Real.rpow_mul hN0.le]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN (by linarith)) (by positivity)

end FamilyEstimate

section ArcEstimates

open Sec3 Sec5b Finset
open scoped Classical

-- Sum the four frequencies and the second form with the first form fixed.
private noncomputable def sliceSum (v : Fin 4 → ℤ) (P : CircleParams) (N : ℝ)
    (L u q : ℕ) (p : Gamma × Gamma)
    (pred : ℕ → ℕ → (Gamma × Gamma) → (Gamma × Gamma) → ℤ → ℤ → ℤ → ℤ → Prop) : ℝ :=
  ∑ p' ∈ familyPairs v P N,
    ∑ n ∈ symBox L, ∑ m ∈ symBox L, ∑ n' ∈ symBox L, ∑ m' ∈ symBox L,
      if pred u q p p' n m n' m' then
        ‖SsumEff q u (tag v p) (tag v p') n m n' m'‖ else 0

private theorem sumBound {α : Type} (s : Finset α) {C D : ℝ} (hc : (s.card : ℝ) ≤ C)
    (hd : 0 ≤ D) (f : α → ℝ) (hf : ∀ x ∈ s, f x ≤ D) : ∑ x ∈ s, f x ≤ C * D := by
  refine (sum_le_card_nsmul s f D hf).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hc hd

private theorem boxSize {N Q e : ℝ} {P : CircleParams} (hN : 1 ≤ N) (he : 0 < e)
    (hu : P.U N ≤ N ^ e) (hQ : paramX N ≤ Q) (hM : Q < paramM N) :
    1 ≤ boxCutoff e P N Q ∧
    (boxCutoff e P N Q : ℝ) ≤ 2 * (N ^ e) ^ 2 * (Q / paramX N) ∧
    (boxCutoff e P N Q : ℝ) ≤ 2 * (N ^ e) ^ 2 * paramT N := by
  have h1 := Real.one_le_rpow hN he.le
  have hx : 1 ≤ paramX N := Real.one_le_rpow hN (by norm_num)
  have hX : 0 < paramX N := by linarith
  have hq : 1 ≤ Q / paramX N := (le_div_iff₀ hX).mpr (by linarith)
  have hr : Q / paramX N ≤ paramT N := (div_le_iff₀ hX).mpr (by rw [mul_comm]; exact hM.le)
  have hy := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 (scaleU P hN).1) hq
  rw [boxCutoff, mul_div_assoc]
  refine ⟨by exact_mod_cast hy.trans (Nat.le_ceil _), ?_⟩
  suffices hh : (⌈N ^ e * P.U N * (Q / paramX N)⌉₊ : ℝ) ≤ 2 * (N ^ e) ^ 2 * (Q / paramX N) from
    ⟨hh, hh.trans (mul_le_mul_of_nonneg_left hr (by positivity))⟩
  refine (Nat.ceil_lt_add_one (by linarith : 0 ≤ N ^ e * P.U N * (Q / paramX N))).le.trans ?_
  have ha := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by linarith : 0 ≤ N ^ e))
    (show 0 ≤ Q / paramX N by linarith)
  linarith

private theorem symSize {L : ℕ} : ((symBox L).card : ℝ) ≤ 2 * (L : ℝ) := by
  have h : (symBox L).card ≤ 2 * L := by rw [symBox, Int.card_Ioo]; omega
  exact_mod_cast h

-- Collect a bound for one fixed (u, p) after summation over q. The factor
-- Q/X cancels against the prefactor of (9.6), leaving X²/T = N/T².
private theorem rhsCollect {v : Fin 4 → ℤ} {P : CircleParams} {N Q e z D F : ℝ}
    (hN : 1 ≤ N) (hQ : paramX N ≤ Q) (hU : P.U N ≤ N ^ e)
    (hD : 0 < D) (hF : 0 < F)
    (hf : ((familyPairs v P N).card : ℝ) ≤ F * N ^ ((delta + e) / 100))
    (pred : ℕ → ℕ → (Gamma × Gamma) → (Gamma × Gamma) → ℤ → ℤ → ℤ → ℤ → Prop)
    (hb : ∀ u ∈ Ico 1 ⌈P.U N⌉₊, ∀ p ∈ familyPairs v P N,
      (1 / (u : ℝ) ^ 4) * (∑ q ∈ Ico ⌈Q⌉₊ ⌈2 * Q⌉₊,
        sliceSum v P N (boxCutoff e P N Q) u q p pred) ≤ Q / paramX N * (D * N ^ z)) :
    lemma9_1RHS v P N Q (boxCutoff e P N Q) pred ≤
      F * D * N * paramT N ^ (2 * (delta - 1)) *
        N ^ (2 * e + (delta + e) / 100 + z - 2 * delta / 100) := by
  have h0 : 0 < N := by linarith
  have hX : 0 < paramX N := Real.rpow_pos_of_pos h0 _
  have hT : 0 < paramT N := Real.rpow_pos_of_pos h0 _
  have hQ' := hX.trans_le hQ
  have hu := (scaleU P hN).1
  have hu0 : 0 < P.U N := by linarith
  rw [orderRHS]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right hU (by positivity))
    (sumBound _ ((uCount hu).trans hU) (show 0 ≤ F * N ^ ((delta + e) / 100) *
      (Q / paramX N * (D * N ^ z)) by positivity) _ ?_) ?_ (by positivity)).trans_eq ?_
  · intro u hu'
    rw [sum_comm, mul_sum]
    exact sumBound _ hf (by positivity) _ (hb u hu')
  · repeat' first | apply sum_nonneg; intro _ _ | apply mul_nonneg | positivity
  · have hscale : paramX N ^ 2 = N / paramT N :=
      (eq_div_iff hT.ne').mpr (by rw [mul_comm]; exact paramT_mul_paramX_sq h0.le)
    calc
      _ = F * D * N * ((N ^ e) ^ 2 * N ^ ((delta + e) / 100) * N ^ z / paramT N ^ 2) := by
        rw [show paramX N ^ 3 = paramX N * (N / paramT N) by rw [← hscale]; ring]
        field_simp
      _ = _ := by
        rw [paramT, ← Real.rpow_mul_natCast h0.le, ← Real.rpow_mul_natCast h0.le,
          ← Real.rpow_mul h0.le, ← Real.rpow_add h0, ← Real.rpow_add h0, ← Real.rpow_sub h0,
          mul_assoc (F * D * N), ← Real.rpow_add h0]
        congr 2
        push_cast
        ring

private theorem finishArc (v : Fin 4 → ℤ) (P : CircleParams) {e z : ℝ} (he : 0 < e)
    (hle : 2 * e + (delta + e) / 100 + z - 2 * delta / 100 ≤ -e) (he1 : e ≤ 1)
    (hu : ∀ N : ℝ, 1 ≤ N → P.U N ≤ N ^ e)
    (pred : ℕ → ℕ → (Gamma × Gamma) → (Gamma × Gamma) → ℤ → ℤ → ℤ → ℤ → Prop)
    {D : ℝ} (hD : 0 < D)
    (hb : ∀ N : ℕ, 1 ≤ N → ∀ Q : ℝ, paramX N ≤ Q → Q < paramM N →
      ∀ u ∈ Ico 1 ⌈P.U N⌉₊, ∀ p ∈ familyPairs v P N,
        (1 / (u : ℝ) ^ 4) * (∑ q ∈ Ico ⌈Q⌉₊ ⌈2 * Q⌉₊,
          sliceSum v P N (boxCutoff e P N Q) u q p pred) ≤ Q / paramX N * (D * (N : ℝ) ^ z)) :
    ∃ η : ℝ, 0 < η ∧ ∃ C : ℝ, 0 < C ∧
      ∀ Υ : SmoothWeight, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        ∀ Q : ℝ, paramX N ≤ Q → Q < paramM N →
          IQPart v Υ P N Q pred ≤ C * N * paramT N ^ (2 * (delta - 1)) * (N : ℝ) ^ (-η) := by
  obtain ⟨F, hF, hf⟩ := familyEstimate v P e he
  obtain ⟨C, hC, hmain⟩ := lemma9_1 v P e he
  refine ⟨e, he, C * (F * D + 1), by positivity, fun Υ => ?_⟩
  obtain ⟨N₀, h₀, h⟩ := hmain Υ
  refine ⟨N₀, h₀, fun N hn Q hQ hM => ?_⟩
  have h1 := h₀.trans hn
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast h1
  have ht : 1 ≤ paramT N := Real.one_le_rpow hN (by norm_num)
  have ht' := Real.one_le_rpow ht (show 0 ≤ 2 * (delta - 1) by linarith [one_lt_delta])
  have hle' := rhsCollect hN hQ (hu _ hN) hD hF (hf _ hN) pred (hb N h1 Q hQ hM)
  have hm := hle'.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hN hle) (by positivity))
  have he' : (N : ℝ) ^ (-(10 : ℝ)) ≤ N * paramT N ^ (2 * (delta - 1)) * (N : ℝ) ^ (-e) :=
    (Real.rpow_le_rpow_of_exponent_le hN (by linarith : -(10 : ℝ) ≤ -e)).trans
      (le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le hN ht'))
  exact (h N hn Q hQ hM pred).trans ((add_le_add (mul_le_mul_of_nonneg_left hm hC.le)
    (mul_le_mul_of_nonneg_left he' hC.le)).trans_eq (by ring))

private theorem sumSlices {v : Fin 4 → ℤ} {P : CircleParams} {N Q e : ℝ} {u : ℕ}
    {p : Gamma × Gamma} {W : ℕ → ℝ} {C D z : ℝ} (hN : 1 ≤ N) (hu : 1 ≤ u)
    (hC : 0 < C) (hD : 0 < D)
    (hw : (∑ q ∈ Ico ⌈Q⌉₊ ⌈2 * Q⌉₊, W q) ≤ C * Q * N ^ e)
    (pred : ℕ → ℕ → (Gamma × Gamma) → (Gamma × Gamma) → ℤ → ℤ → ℤ → ℤ → Prop)
    (hb : ∀ q ∈ Ico ⌈Q⌉₊ ⌈2 * Q⌉₊, paramX N * sliceSum v P N (boxCutoff e P N Q) u q p pred ≤
      W q * (D * N ^ z)) :
    (1 / (u : ℝ) ^ 4) * (∑ q ∈ Ico ⌈Q⌉₊ ⌈2 * Q⌉₊,
      sliceSum v P N (boxCutoff e P N Q) u q p pred) ≤ Q / paramX N * (C * D * N ^ (z + e)) := by
  have h0 : 0 < N := by linarith
  have hx : 0 < paramX N := Real.rpow_pos_of_pos h0 _
  have hs := sum_le_sum hb
  rw [← mul_sum, ← sum_mul] at hs
  have hu' : 1 ≤ (u : ℝ) := by exact_mod_cast hu
  have hu4 : 1 / (u : ℝ) ^ 4 ≤ 1 := div_le_self zero_le_one (one_le_pow₀ hu')
  refine (mul_le_of_le_one_left ?_ hu4).trans ?_
  · simp only [sliceSum]
    positivity
  apply le_of_mul_le_mul_left _ hx
  refine hs.trans ((mul_le_mul_of_nonneg_right hw (by positivity)).trans_eq ?_)
  rw [Real.rpow_add h0]
  field_simp

-- Both (9.7) and (9.10) admit the common saving N^(-41/1000) on X times
-- the modular sum, apart from the gcd weight. The four box counts cost
-- at most 4^4 N^(8/100000) T^4, leaving a saving of at least N^(-1/2000).
private theorem sliceBound {v : Fin 4 → ℤ} {P : CircleParams} {N Q F D W : ℝ} {u q : ℕ}
    {p : Gamma × Gamma} (hN : 1 ≤ N) (hQ : paramX N ≤ Q) (hM : Q < paramM N)
    (hF : 0 < F) (hD : 0 < D) (hW : 0 ≤ W)
    (hf : ((familyPairs v P N).card : ℝ) ≤ F * N ^ ((delta + 1 / 100000) / 100))
    (pred : ℕ → ℕ → (Gamma × Gamma) → (Gamma × Gamma) → ℤ → ℤ → ℤ → ℤ → Prop)
    (hb : ∀ p' ∈ familyPairs v P N, ∀ n ∈ symBox (stdBoxCutoff P N Q),
      ∀ m ∈ symBox (stdBoxCutoff P N Q), ∀ n' ∈ symBox (stdBoxCutoff P N Q),
      ∀ m' ∈ symBox (stdBoxCutoff P N Q), pred u q p p' n m n' m' →
      paramX N * ‖SsumEff q u (tag v p) (tag v p') n m n' m'‖ ≤ W * (D * N ^ (-(41 / 1000 : ℝ)))) :
    paramX N * sliceSum v P N (stdBoxCutoff P N Q) u q p pred ≤
      W * (F * 4 ^ 4 * D * N ^ ((delta + 1 / 100000) / 100 - 1 / 2000)) := by
  have h0 : 0 < N := by linarith
  have ht : 0 < paramT N := Real.rpow_pos_of_pos h0 _
  let B := 4 * (N ^ (1 / 100000 : ℝ)) ^ 2 * paramT N
  have hB : 0 < B := by dsimp [B]; positivity
  have hL : ((symBox (stdBoxCutoff P N Q)).card : ℝ) ≤ B := by
    refine symSize.trans ?_
    have h := (boxSize hN (by norm_num) (scaleU P hN).2.2 hQ hM).2.2
    dsimp only [stdBoxCutoff, B]
    linarith
  simp only [sliceSum, mul_sum]
  let A := W * (D * N ^ (-(41 / 1000 : ℝ)))
  have ha : 0 ≤ A := by dsimp [A]; positivity
  refine (sumBound _ hf (show 0 ≤ B * (B * (B * (B * A))) by positivity) _ ?_).trans ?_
  · refine fun p' hp' => sumBound _ hL (by positivity) _ fun n hn =>
      sumBound _ hL (by positivity) _ fun m hm => sumBound _ hL (by positivity) _ fun n' hn' =>
      sumBound _ hL ha _ fun m' hm' => ?_
    split
    · exact hb p' hp' n hn m hm n' hn' m' hm' ‹_›
    · rw [mul_zero]; exact ha
  · have he : (N ^ ((delta + 1 / 100000) / 100) * ((N ^ (1 / 100000 : ℝ)) ^ 8 *
        paramT N ^ 4) * N ^ (-(41 / 1000 : ℝ))) ≤ N ^ ((delta + 1 / 100000) / 100 - 1 / 2000) := by
      simp only [paramT, ← Real.rpow_mul_natCast h0.le, ← Real.rpow_add h0]
      apply Real.rpow_le_rpow_of_exponent_le hN
      push_cast
      linarith
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ F * 4 ^ 4 * D)) hW)
    dsimp only [A, B]
    ring

private theorem modScale {N : ℝ} {q : ℕ} (hN : 1 ≤ N) (hq : paramX N ≤ (q : ℝ))
    {r : ℝ} (hr : 0 ≤ r) :
    paramX N / (q : ℝ) ^ r ≤ N ^ ((99 / 200 : ℝ) * (1 - r)) := by
  have h0 : 0 < N := by linarith
  have hx : 0 < paramX N := Real.rpow_pos_of_pos h0 _
  rw [Real.rpow_mul h0.le, ← paramX, Real.rpow_sub hx, Real.rpow_one]
  exact div_le_div_of_nonneg_left hx.le (by positivity) (Real.rpow_le_rpow hx.le hq hr)

private theorem gcdSmall {a : ℤ} (ha : a ≠ 0) (b : ℤ) :
    ((Int.gcd a b : ℕ) : ℝ) ≤ |(a : ℝ)| := by
  have h : Int.gcd a b ≤ a.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr ha) (Nat.gcd_dvd_left _ _)
  simpa only [Nat.cast_natAbs, Int.cast_abs] using
    (show (Int.gcd a b : ℝ) ≤ (a.natAbs : ℝ) from Nat.cast_le.mpr h)

private theorem offFactor {N K : ℝ} {q u : ℕ} {a b : ℤ} (hN : 1 ≤ N) (hq : paramX N ≤ (q : ℝ))
    (hu : 1 ≤ u) (hu' : (u : ℝ) ≤ N ^ (1 / 100000 : ℝ)) (hK : 0 < K)
    (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b)
    (ha' : |(a : ℝ)| ≤ K * paramT N) (hb' : |(b : ℝ)| ≤ K * paramT N)
    {C : ℝ} (hC : 0 < C) :
    paramX N * (C * ((q : ℝ) / (q0Val q u : ℝ)) ^ 2 *
      ((((Int.gcd (a ^ 2) (q0Val q u : ℤ) : ℕ) : ℝ) *
        ((Int.gcd (b ^ 2) (q0Val q u : ℤ) : ℕ) : ℝ)) ^ (1 / 2 : ℝ) / (q : ℝ) ^ (5 / 4 : ℝ)) *
      ((Int.gcd (a - b) (q : ℤ) : ℕ) : ℝ) ^ (1 / 4 : ℝ)) ≤
      1 * (C * K ^ 2 * (2 * K) * N ^ (-(41 / 1000 : ℝ))) := by
  have h0 : 0 < N := by linarith
  have hx : 1 ≤ paramX N := Real.one_le_rpow hN (by norm_num)
  have ht : 0 < paramT N := Real.rpow_pos_of_pos h0 _
  have hq1 : 1 ≤ q := by exact_mod_cast hx.trans hq
  have hd (c : ℤ) (hc : 0 < c) (hc' : |(c : ℝ)| ≤ K * paramT N) :
      (Int.gcd (c ^ 2) (q0Val q u : ℤ) : ℝ) ≤ (K * paramT N) ^ 2 := by
    refine (gcdSmall (pow_ne_zero 2 hc.ne') _).trans ?_
    rw [Int.cast_pow, abs_pow]
    gcongr
  have hg := Real.rpow_le_rpow (by positivity) (mul_le_mul (hd a ha ha') (hd b hb hb')
    (by positivity) (by positivity)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← sq, ← Real.rpow_natCast_mul (by positivity)] at hg
  norm_num at hg
  have hab : |(a : ℝ) - (b : ℝ)| ≤ 2 * (K * paramT N) :=
    (abs_sub _ _).trans (by linarith)
  have hg' := (gcdSmall (sub_ne_zero.mpr hne) q)
  rw [Int.cast_sub] at hg'
  have h1 : (1 : ℝ) ≤ (Int.gcd (a - b) (q : ℤ) : ℝ) := by
    exact_mod_cast (Nat.gcd_pos_of_pos_right (a - b).natAbs (Int.natAbs_pos.mpr
      (by exact_mod_cast (show q ≠ 0 by omega) : (q : ℤ) ≠ 0)))
  have hv := (rpowSmall h1 (show (1 / 4 : ℝ) ≤ 1 by norm_num)).trans (hg'.trans hab)
  have hu2 := (q_div_q0Val_le hq1 hu).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hu' 2)
  refine le_trans (b := paramX N * (C * ((N ^ (1 / 100000 : ℝ)) ^ 2) ^ 2 *
      ((K * paramT N) ^ 2 / (q : ℝ) ^ (5 / 4 : ℝ)) * (2 * (K * paramT N)))) ?_ ?_
  · have hxp : 0 < paramX N := by linarith
    gcongr
  · have hr := modScale hN hq (show (0 : ℝ) ≤ 5 / 4 by norm_num)
    have he : (N ^ (1 / 100000 : ℝ)) ^ 4 * paramT N ^ 3 *
        (paramX N / (q : ℝ) ^ (5 / 4 : ℝ)) ≤ N ^ (-(41 / 1000 : ℝ)) := by
      refine (mul_le_mul_of_nonneg_left hr (by positivity :
        0 ≤ (N ^ (1 / 100000 : ℝ)) ^ 4 * paramT N ^ 3)).trans ?_
      simp only [paramT, ← Real.rpow_mul_natCast h0.le, ← Real.rpow_add h0]
      exact Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
    rw [one_mul]
    exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left he (by positivity :
      0 ≤ C * K ^ 2 * (2 * K)))

end ArcEstimates

/-- Paper: §9, Proposition 9.2, eq. (9.7), p. 49.
Off-diagonal minor-arc bound: for any primitive positive null quadruple `v` (covering
`swapCoord j v₀` for all `j : Fin 4`, Deviation: E-207) and any `P : CircleParams`, there exist
$\eta > 0$ and $C > 0$ (uniform in $Q \in [X, M)$ and independent of $\Upsilon$) such that for
every smooth weight $\Upsilon$, all sufficiently large $N$, and all $X \le Q < M$:
$$\mathcal{I}_Q^{(\neq)} \le C N T^{2(\delta - 1)} N^{-\eta}.$$ -/
theorem prop9_2 (v : Fin 4 → ℤ)
    (hv : descartesForm v = 0 ∧ IsPrimitiveQuadruple v ∧ 0 < v 0 + v 1 + v 2 + v 3)
    (P : Sec3.CircleParams) :
    ∃ η : ℝ, 0 < η ∧ ∃ C : ℝ, 0 < C ∧
      ∀ Υ : Sec3.SmoothWeight, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        ∀ Q : ℝ, Sec3.paramX N ≤ Q → Q < Sec3.paramM N →
          IQNe v Υ P N Q ≤ C * (N : ℝ) * Sec3.paramT N ^ (2 * (Sec3.delta - 1)) * (N : ℝ) ^ (-η) := by
  obtain ⟨K, hK, hsize⟩ := formSize v P
  obtain ⟨C, hC, hs⟩ := SsumEff_bound_5_7
  obtain ⟨F, hF, hf⟩ := familyEstimate v P (1 / 100000) (by norm_num)
  let z := (Sec3.delta + 1 / 100000) / 100 - 1 / 2000
  let D := C * K ^ 2 * (2 * K)
  have hD : 0 < D := by dsimp [D]; positivity
  refine finishArc v P (e := 1 / 100000) (z := z + 1 / 100000)
    (by norm_num) (by dsimp [z]; linarith) (by norm_num) (fun _ h => (scaleU P h).2.2)
    (offDiagPred v) (D := 2 * (F * 4 ^ 4 * D)) (by positivity) ?_
  intro N hn Q hQ hM u hu p hp
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast hn
  have hX : 1 ≤ Sec3.paramX N := Real.one_le_rpow hN (by norm_num)
  have hw : (∑ _q ∈ Finset.Ico ⌈Q⌉₊ ⌈2 * Q⌉₊, (1 : ℝ)) ≤
      2 * Q * (N : ℝ) ^ (1 / 100000 : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact (qCount (hX.trans hQ)).trans (le_mul_of_one_le_right
      (by linarith) (Real.one_le_rpow hN (by norm_num)))
  have hu' := (Finset.mem_Ico.mp hu).1
  have hU := (Nat.lt_ceil.mp (Finset.mem_Ico.mp hu).2).le.trans (scaleU P hN).2.2
  refine sumSlices hN hu' (by norm_num) (by positivity) hw (offDiagPred v) ?_
  intro q hq
  refine sliceBound hN hQ hM hF hD zero_le_one (hf _ hN) (offDiagPred v) ?_
  intro p' hp' n _ m _ n' _ m' _ hne
  have hv₁ := occurs_valid_of_cone hv (Sec3.mem_familyPairs.mp hp)
  have hv₂ := occurs_valid_of_cone hv (Sec3.mem_familyPairs.mp hp')
  obtain ⟨hq1, hqQ, _⟩ := denomBounds hN hQ hq
  exact (mul_le_mul_of_nonneg_left (hs q u hq1 hu' _ _ hv₁ hv₂ n m n' m')
    (by linarith : 0 ≤ Sec3.paramX N)).trans (offFactor hN (hQ.trans hqQ) hu' hU hK
      hv₁.2.2.1 hv₂.2.2.1 (Ne.symm hne) (hsize _ hn p hp).1 (hsize _ hn p' hp').1 hC)

/-- Paper: §9, eq. (9.11), p. 50.
Exponent identity $X^{-1/8} T^{35/8} = N^{-29/1600}$ under eq. (3.1). -/
theorem prop9_3_exponent {N : ℝ} (hN : 0 ≤ N) :
    Sec3.paramX N ^ (-(1 / 8 : ℝ)) * Sec3.paramT N ^ (35 / 8 : ℝ) = N ^ (-(29 / 1600 : ℝ)) := by
  rcases hN.eq_or_lt with rfl | hNpos
  · simp [Sec3.paramX, Sec3.paramT]
  · simp only [Sec3.paramX, Sec3.paramT]
    rw [← Real.rpow_mul (le_of_lt hNpos), ← Real.rpow_mul (le_of_lt hNpos),
      ← Real.rpow_add hNpos]
    congr 1
    norm_num

section DiagonalBounds

open Sec3 Sec5b Finset

private theorem multipleSum {Q : ℝ} (hQ : 1 ≤ Q) {d : ℕ} (hd : 0 < d) :
    (∑ q ∈ Ico ⌈Q⌉₊ ⌈2 * Q⌉₊, if d ∣ q then (d : ℝ) else 0) ≤ 2 * Q := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  let S := (Ico ⌈Q⌉₊ ⌈2 * Q⌉₊).filter (d ∣ ·)
  have he (q : ℕ) (hq : q ∈ S) : d * (q / d) = q := Nat.mul_div_cancel' (mem_filter.mp hq).2
  have hc : S.card ≤ (Ico 1 ⌈2 * Q / d⌉₊).card := by
    refine card_le_card_of_injOn (fun q => q / d) ?_ ?_
    · intro q hq
      have h := mem_Ico.mp (mem_filter.mp hq).1
      have hq1 : 1 ≤ q := by exact_mod_cast (hQ.trans ((Nat.le_ceil Q).trans (Nat.cast_le.mpr h.1)))
      refine mem_Ico.mpr ⟨?_, Nat.lt_ceil.mpr ((lt_div_iff₀ hd').mpr ?_)⟩
      · exact Nat.div_pos (Nat.le_of_dvd hq1 (mem_filter.mp hq).2) hd
      · rw [mul_comm, ← Nat.cast_mul, he q hq]
        exact Nat.lt_ceil.mp h.2
    · intro q hq r hr heq
      exact (he q hq).symm.trans ((congrArg (d * ·) heq).trans (he r hr))
  have hct : ((Ico 1 ⌈2 * Q / d⌉₊).card : ℝ) ≤ 2 * Q / d := by
    by_cases h : 1 ≤ 2 * Q / d
    · exact uCount h
    · have hle : ⌈2 * Q / d⌉₊ ≤ 1 := Nat.ceil_le.mpr (by push_cast; linarith)
      rw [Nat.card_Ico, Nat.sub_eq_zero_of_le hle, Nat.cast_zero]
      positivity
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact (le_div_iff₀ hd').mp ((Nat.cast_le.mpr hc).trans hct)

private noncomputable def divisorCost (K e : ℝ) :=
  2 * PaperLib.Nat.divisorRpowBoundConst e * (K ^ 2) ^ e

private theorem divisorCost_pos {K e : ℝ} (hK : 0 < K) (he : 0 < e) : 0 < divisorCost K e := by
  have := PaperLib.Nat.divisorRpowBoundConst_pos he
  rw [divisorCost]
  positivity

-- Sum first over divisors of a². Each divisor of the reduced denominator
-- also divides q, and its weight cancels the spacing of those multiples.
private theorem gcdAverage {N Q K e : ℝ} {a : ℤ} (hN : 1 ≤ N) (hQ : paramX N ≤ Q)
    (he : 0 < e) (ha : 0 < a) (hs : |(a : ℝ)| ≤ K * paramT N) (u : ℕ) :
    (∑ q ∈ Ico ⌈Q⌉₊ ⌈2 * Q⌉₊, (Int.gcd (a ^ 2) (q0Val q u : ℤ) : ℝ)) ≤
      divisorCost K e * Q * N ^ e := by
  let t := (a ^ 2).natAbs
  have ht : t ≠ 0 := Int.natAbs_ne_zero.mpr (pow_ne_zero _ ha.ne')
  have hq1 : 1 ≤ Q := (Real.one_le_rpow hN (by norm_num)).trans hQ
  have h0 : 0 < N := by linarith
  have hz : (t : ℝ) ≤ K ^ 2 * N := by
    dsimp only [t]
    rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_pow, abs_pow]
    refine (pow_le_pow_left₀ (abs_nonneg _) hs 2).trans ?_
    rw [mul_pow, paramT, ← Real.rpow_mul_natCast h0.le]
    exact mul_le_mul_of_nonneg_left (rpowSmall hN (by norm_num)) (sq_nonneg _)
  have hdiv := PaperLib.Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow he t
  have hw := PaperLib.Nat.divisorRpowBoundConst_pos he
  have hle (q : ℕ) (hq : q ∈ Ico ⌈Q⌉₊ ⌈2 * Q⌉₊) :
      (Int.gcd (a ^ 2) (q0Val q u : ℤ) : ℝ) ≤
        ∑ d ∈ t.divisors, if d ∣ q then (d : ℝ) else 0 := by
    rw [Int.gcd, Int.natAbs_natCast]
    have hm : Nat.gcd t (q0Val q u) ∈ t.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, ht⟩
    have hd := (Nat.gcd_dvd_right t (q0Val q u)).trans (q0Val_dvd _ _ (denomBounds hN hQ hq).1)
    refine le_trans ?_ (single_le_sum (f := fun d => if d ∣ q then (d : ℝ) else 0)
      (fun _ _ => by split <;> positivity) hm)
    simp only [hd, ↓reduceIte]
    exact le_rfl
  refine (sum_le_sum hle).trans ?_
  rw [sum_comm]
  refine (sumBound _ hdiv (by linarith : 0 ≤ 2 * Q) _
    (fun d hd => multipleSum hq1 (Nat.pos_of_mem_divisors hd))).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Nat.cast_nonneg _) hz he.le) hw.le) (by linarith : 0 ≤ 2 * Q)).trans_eq ?_
  rw [Real.mul_rpow (sq_nonneg _) h0.le, divisorCost]
  ring

private theorem effBox {u q L : ℕ} {m : ℤ} (hm : m ∈ symBox L) :
    effM u q m ∈ symBox (2 * L) ∧ |(effM u q m : ℝ)| ≤ 2 * L := by
  have he : effM u q m ∈ symBox (2 * L) := by
    rw [mem_symBox_iff] at hm ⊢
    rw [effM]
    split <;> omega
  refine ⟨he, ?_⟩
  have hh := (abs_lt.mpr (mem_symBox_iff.mp he)).le
  exact_mod_cast hh

private theorem evalBound {K T : ℝ} {f : BinaryQuadForm} (hK : 0 < K) (hT : 0 < T)
    (hf : |(f.A : ℝ)| ≤ K * T ∧ |(f.B : ℝ)| ≤ K * T ∧ |(f.C : ℝ)| ≤ K * T)
    (u q : ℕ) {L : ℕ} {m n : ℤ} (hm : m ∈ symBox L) (hn : n ∈ symBox L) :
    |(f.eval (effM u q m) (-n) : ℝ)| ≤ 9 * K * T * (L : ℝ) ^ 2 := by
  have hm' := (effBox (u := u) (q := q) hm).2
  have hn' : |(n : ℝ)| ≤ L := by exact_mod_cast (abs_lt.mpr (mem_symBox_iff.mp hn)).le
  rw [BinaryQuadForm.eval]
  push_cast
  refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
  simp only [abs_mul, abs_pow, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  obtain ⟨ha, hb, hc⟩ := hf
  refine le_trans (b := K * T * (2 * (L : ℝ)) ^ 2 + 2 * (K * T) * (2 * L) * L +
    K * T * (L : ℝ) ^ 2) ?_ (by ring_nf; exact le_rfl)
  gcongr

private theorem dualDiff {K T : ℝ} {a b : ℤ} {L : ℕ} (hK : 0 < K) (hT : 1 ≤ T)
    (ha : |(a : ℝ)| ≤ 9 * K * T * (L : ℝ) ^ 2)
    (hb : |(b : ℝ)| ≤ 9 * K * T * (L : ℝ) ^ 2) :
    |((a - b : ℤ) : ℝ)| ^ (1 / 2 : ℝ) ≤ Real.sqrt (18 * K) * T * L := by
  rw [← Real.sqrt_eq_rpow, Int.cast_sub, Real.sqrt_le_iff]
  refine ⟨by positivity, (abs_sub _ _).trans ?_⟩
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  have ht : T ≤ T ^ 2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht
    (by positivity : 0 ≤ 18 * K)) (by positivity : 0 ≤ (L : ℝ) ^ 2)]

private theorem distinctFactor {N K C : ℝ} {q u L : ℕ} {a b : ℤ} (hN : 1 ≤ N)
    (hq : paramX N ≤ (q : ℝ)) (hu : 1 ≤ u) (hu' : (u : ℝ) ≤ N ^ (1 / 100000 : ℝ))
    (hL : (L : ℝ) ≤ 2 * (N ^ (1 / 100000 : ℝ)) ^ 2 * paramT N)
    (hK : 0 < K) (hC : 0 < C)
    (hd : |((a - b : ℤ) : ℝ)| ^ (1 / 2 : ℝ) ≤ Real.sqrt (18 * K) * paramT N * L)
    {W : ℝ} (hW : 0 ≤ W) :
    paramX N * (C * ((q : ℝ) / (q0Val q u : ℝ)) ^ 5 *
      (W / (q : ℝ) ^ (9 / 8 : ℝ)) * |((a - b : ℤ) : ℝ)| ^ (1 / 2 : ℝ)) ≤
      W * (C * Real.sqrt (18 * K) * 2 * N ^ (-(41 / 1000 : ℝ))) := by
  have h0 : 0 < N := by linarith
  have hx : 1 ≤ paramX N := Real.one_le_rpow hN (by norm_num)
  have hxp : 0 < paramX N := by linarith
  have ht : 0 < paramT N := Real.rpow_pos_of_pos h0 _
  have hq1 : 1 ≤ q := by exact_mod_cast hx.trans hq
  have hu2 := (q_div_q0Val_le hq1 hu).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hu' 2)
  have hv := hd.trans (mul_le_mul_of_nonneg_left hL (by positivity))
  refine le_trans (b := paramX N * (C * ((N ^ (1 / 100000 : ℝ)) ^ 2) ^ 5 *
    (W / (q : ℝ) ^ (9 / 8 : ℝ)) * (Real.sqrt (18 * K) * paramT N *
    (2 * (N ^ (1 / 100000 : ℝ)) ^ 2 * paramT N)))) ?_ ?_
  · gcongr
  have hr := modScale hN hq (show (0 : ℝ) ≤ 9 / 8 by norm_num)
  have he : (N ^ (1 / 100000 : ℝ)) ^ 12 * paramT N ^ 2 *
      (paramX N / (q : ℝ) ^ (9 / 8 : ℝ)) ≤ N ^ (-(41 / 1000 : ℝ)) := by
    refine (mul_le_mul_of_nonneg_left hr (by positivity :
      0 ≤ (N ^ (1 / 100000 : ℝ)) ^ 12 * paramT N ^ 2)).trans ?_
    simp only [paramT, ← Real.rpow_mul_natCast h0.le, ← Real.rpow_add h0]
    exact Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ C * Real.sqrt (18 * K) * 2)) hW)
  ring

end DiagonalBounds

/-- Paper: §9, Proposition 9.3, eq. (9.10), p. 50.
Diagonal distinct-dual minor-arc bound: for any primitive positive null quadruple `v`
(Deviation: E-207) and any `P : CircleParams`, there exist $\eta > 0$ and $C > 0$ (uniform in
$Q \in [X, M)$ and independent of $\Upsilon$) such that for every smooth weight $\Upsilon$, all
sufficiently large $N$, and all $X \le Q < M$:
$$\mathcal{I}_Q^{(=, \neq)} \le C N T^{2(\delta - 1)} N^{-\eta}.$$
Deviation: E-902. Explicitly restores the standing Section 9 lower bound $X \le Q$ (omitted
from the printed statement "Assuming $Q < XT$", yet required to invoke Lemma 9.1). -/
theorem prop9_3 (v : Fin 4 → ℤ)
    (hv : descartesForm v = 0 ∧ IsPrimitiveQuadruple v ∧ 0 < v 0 + v 1 + v 2 + v 3)
    (P : Sec3.CircleParams) :
    ∃ η : ℝ, 0 < η ∧ ∃ C : ℝ, 0 < C ∧
      ∀ Υ : Sec3.SmoothWeight, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        ∀ Q : ℝ, Sec3.paramX N ≤ Q → Q < Sec3.paramM N →
          IQEqNe v Υ P N Q ≤
            C * (N : ℝ) * Sec3.paramT N ^ (2 * (Sec3.delta - 1)) * (N : ℝ) ^ (-η) := by
  obtain ⟨K, hK, hsize⟩ := formSize v P
  obtain ⟨C, hC, hs⟩ := SsumEff_bound_5_9
  obtain ⟨F, hF, hf⟩ := familyEstimate v P (1 / 100000) (by norm_num)
  let z := (Sec3.delta + 1 / 100000) / 100 - 1 / 2000
  let D := C * Real.sqrt (18 * K) * 2
  have hD : 0 < D := by dsimp [D]; positivity
  have he : (0 : ℝ) < 1 / 100000 := by norm_num
  have hd := divisorCost_pos hK he
  refine finishArc v P (z := z + 1 / 100000) he (by dsimp [z]; linarith)
    (by norm_num) (fun _ h => (scaleU P h).2.2) (dualNePred v)
    (D := divisorCost K (1 / 100000) * (F * 4 ^ 4 * D)) (by positivity) ?_
  intro N hn Q hQ hM u hu p hp
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast hn
  have hX : 1 ≤ Sec3.paramX N := Real.one_le_rpow hN (by norm_num)
  have hT : 1 ≤ Sec3.paramT N := Real.one_le_rpow hN (by norm_num)
  have ht : 0 < Sec3.paramT N := by linarith
  have hv₁ := occurs_valid_of_cone hv (Sec3.mem_familyPairs.mp hp)
  have hw := gcdAverage hN hQ he hv₁.2.2.1 (hsize _ hn p hp).1 u
  have hu' := (Finset.mem_Ico.mp hu).1
  have hU := (Nat.lt_ceil.mp (Finset.mem_Ico.mp hu).2).le.trans (scaleU P hN).2.2
  have hL := (boxSize hN he (scaleU P hN).2.2 hQ hM).2.2
  refine sumSlices hN hu' hd (by positivity) hw (dualNePred v) ?_
  intro q hq
  refine sliceBound hN hQ hM hF hD (Nat.cast_nonneg _) (hf _ hN) (dualNePred v) ?_
  intro p' hp' n hn' m hm n' hn'' m' hm' hne
  have hv₂ := occurs_valid_of_cone hv (Sec3.mem_familyPairs.mp hp')
  obtain ⟨hq1, hqQ, _⟩ := denomBounds hN hQ hq
  have ha := evalBound hK ht (hsize _ hn p hp).2 u (q0Val q u) hm hn'
  have hb := evalBound hK ht (hsize _ hn p' hp').2 u (q0Val q u) hm' hn''
  exact (mul_le_mul_of_nonneg_left (hs q u hq1 hu' _ _ hv₁ hv₂ hne.1.symm n m n' m' hne.2)
    (by linarith : 0 ≤ Sec3.paramX N)).trans (distinctFactor hN (hQ.trans hqQ) hu' hU hL hK hC
      (dualDiff hK hT ha hb) (Nat.cast_nonneg _))

section MatchingDual

open Sec3 Sec5b Finset
open scoped Classical

private theorem doubleBox {L : ℕ} {n : ℤ} (hn : n ∈ symBox L) : n ∈ symBox (2 * L) := by
  rw [mem_symBox_iff] at hn ⊢
  omega

private theorem effInjective (u d : ℕ) : Function.Injective (effM u d) := by
  intro a b hab
  simp only [effM] at hab
  split at hab <;> omega

-- In the odd-odd case the image consists only of even first coordinates.
-- Both parities give injections into the same matching-form count.
private theorem matchCount (v : Fin 4 → ℤ) (P : CircleParams) (N : ℝ) (L u q : ℕ)
    (p : Gamma × Gamma) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ p' ∈ familyPairs v P N, ∀ n m n' m' : ℤ, dualEqPred v u q p p' n m n' m' →
      ‖SsumEff q u (tag v p) (tag v p') n m n' m'‖ ≤ B) :
    sliceSum v P N L u q p (dualEqPred v) ≤
      ((hits v (familyPairs v P N) p (2 * L)).card : ℝ) * B := by
  let A := familyPairs v P N ×ˢ quad (symBox L)
  let pred := fun z : (Gamma × Gamma) × (ℤ × ℤ) × ℤ × ℤ =>
    dualEqPred v u q p z.1 z.2.1.1 z.2.1.2 z.2.2.1 z.2.2.2
  let f := fun z : (Gamma × Gamma) × (ℤ × ℤ) × ℤ × ℤ =>
    ‖SsumEff q u (tag v p) (tag v z.1) z.2.1.1 z.2.1.2 z.2.2.1 z.2.2.2‖
  let φ := fun z : (Gamma × Gamma) × (ℤ × ℤ) × ℤ × ℤ =>
    (z.1, (effM u (q0Val q u) z.2.1.2, z.2.1.1), (effM u (q0Val q u) z.2.2.2, z.2.2.1))
  have hc : (A.filter pred).card ≤ (hits v (familyPairs v P N) p (2 * L)).card := by
    refine card_le_card_of_injOn φ ?_ ?_
    · rintro ⟨p', ⟨n, m⟩, n', m'⟩ hz
      have hx := mem_filter.mp (mem_coe.mp hz)
      simp only [A, mem_product, quad, pred, dualEqPred] at hx
      obtain ⟨⟨hp', ⟨hn, hm⟩, hn', hm'⟩, hs, he⟩ := hx
      simp only [mem_coe, hits, mem_filter, mem_product, φ]
      refine ⟨⟨hp', ⟨(effBox hm).1, doubleBox hn⟩, (effBox hm').1, doubleBox hn'⟩, hs, ?_⟩
      rw [ShiftedQuadForm.eval, ShiftedQuadForm.eval, hs, he]
    · rintro ⟨r, ⟨n, m⟩, n', m'⟩ _ ⟨s, ⟨i, j⟩, i', j'⟩ _ he
      simp only [φ, Prod.mk.injEq, (effInjective u (q0Val q u)).eq_iff] at he
      exact Prod.ext he.1 (Prod.ext (Prod.ext he.2.1.2 he.2.1.1) (Prod.ext he.2.2.2 he.2.2.1))
  have he : sliceSum v P N L u q p (dualEqPred v) = ∑ z ∈ A.filter pred, f z := by
    simp only [sum_filter, A, quad, sum_product, f, pred, sliceSum]
  rw [he]
  exact sumBound _ (Nat.cast_le.mpr hc) hB _ fun z hz =>
    hb _ (mem_product.mp (mem_filter.mp hz).1).1 _ _ _ _ (mem_filter.mp hz).2

private theorem matchFactor {N Q e C : ℝ} {u q : ℕ} {a b : ℤ} (hN : 1 ≤ N)
    (hQ : paramX N ≤ Q) (hq : Q ≤ (q : ℝ)) (hu : 1 ≤ u)
    (hu' : (u : ℝ) ^ 4 ≤ N ^ (e / 2)) (hC : 0 < C) (hab : b = a) :
    C * ((q : ℝ) / (q0Val q u : ℝ)) ^ 2 *
      ((((Int.gcd (a ^ 2) (q0Val q u : ℤ) : ℕ) : ℝ) *
        ((Int.gcd (b ^ 2) (q0Val q u : ℤ) : ℕ) : ℝ)) ^ (1 / 2 : ℝ) / (q : ℝ) ^ (5 / 4 : ℝ)) *
      ((Int.gcd (a - b) (q : ℤ) : ℕ) : ℝ) ^ (1 / 4 : ℝ) ≤
      C * N ^ (e / 2) * (Int.gcd (a ^ 2) (q0Val q u : ℤ) : ℝ) / Q := by
  have hQ1 : 1 ≤ Q := (Real.one_le_rpow hN (by norm_num)).trans hQ
  have hq1 : 1 ≤ q := by exact_mod_cast hQ1.trans hq
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  have hQ0 : 0 < Q := by linarith
  have hu2 : ((q : ℝ) / (q0Val q u : ℝ)) ^ 2 ≤ N ^ (e / 2) := by
    refine (pow_le_pow_left₀ (by positivity) (q_div_q0Val_le hq1 hu) 2).trans ?_
    rw [← pow_mul]; exact hu'
  rw [hab, sub_self, Int.gcd_zero_left, Int.natAbs_natCast, ← sq, ← Real.sqrt_eq_rpow,
    Real.sqrt_sq (by positivity), show (5 / 4 : ℝ) = 1 + 1 / 4 by norm_num,
    Real.rpow_add hq0, Real.rpow_one]
  have hr : 0 < (q : ℝ) ^ (1 / 4 : ℝ) := by positivity
  refine le_trans (b := C * ((q : ℝ) / (q0Val q u : ℝ)) ^ 2 *
    (Int.gcd (a ^ 2) (q0Val q u : ℤ) : ℝ) / q) (le_of_eq ?_) ?_
  · field_simp
  · have h0 : 0 < N := by linarith
    gcongr

-- Use both M ≪ N^(2e) Q/X and M ≪ N^(2e) T for the doubled cutoff.
-- This preserves the factor Q/X in the matching count, even near Q = X.
private theorem hitScale {N Q e : ℝ} {M : ℕ} (hN : 1 ≤ N) (he : 0 < e) (he' : e ≤ 1 / 1000)
    (h₁ : (M : ℝ) ≤ 4 * (N ^ e) ^ 2 * (Q / paramX N))
    (h₂ : (M : ℝ) ≤ 4 * (N ^ e) ^ 2 * paramT N) :
    (paramT N * M) ^ e * ((M : ℝ) ^ 2 + paramT N * M) ≤
      4 ^ e * 20 * N ^ (5 * e) * paramT N * (Q / paramX N) := by
  have h0 : 0 < N := by linarith
  have ht : 0 < paramT N := Real.rpow_pos_of_pos h0 _
  have h1 := Real.one_le_rpow hN he.le
  have h3 : 0 ≤ Q / paramX N := by
    by_contra! h
    have := mul_neg_of_pos_of_neg (by positivity : 0 < 4 * (N ^ e) ^ 2) h
    linarith [Nat.cast_nonneg (α := ℝ) M]
  have htM : paramT N * M ≤ 4 * N := by
    refine (mul_le_mul_of_nonneg_left h₂ ht.le).trans ?_
    rw [show paramT N * (4 * (N ^ e) ^ 2 * paramT N) = 4 * ((N ^ e) ^ 2 * paramT N ^ 2) by ring,
      paramT, ← Real.rpow_mul_natCast h0.le, ← Real.rpow_mul_natCast h0.le, ← Real.rpow_add h0]
    exact mul_le_mul_of_nonneg_left (rpowSmall hN (by push_cast; linarith)) (by norm_num)
  have hsq : (M : ℝ) ^ 2 + paramT N * M ≤
      20 * (N ^ e) ^ 4 * paramT N * (Q / paramX N) := by
    have h4 : (N ^ e) ^ 2 ≤ (N ^ e) ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
    have hle := mul_le_mul_of_nonneg_left (h₁.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h4 (by norm_num : (0 : ℝ) ≤ 4)) h3)) ht.le
    linarith [mul_le_mul h₁ h₂ (Nat.cast_nonneg _) (by positivity)]
  refine (mul_le_mul (Real.rpow_le_rpow (by positivity) htM he.le) hsq
    (by positivity) (by positivity)).trans_eq ?_
  rw [Real.mul_rpow (by norm_num) h0.le, show 5 * e = e * ↑(5 : ℕ) by push_cast; ring,
    Real.rpow_mul_natCast h0.le]
  ring

private theorem hitEstimate (v : Fin 4 → ℤ)
    (hv : descartesForm v = 0 ∧ IsPrimitiveQuadruple v ∧ 0 < v 0 + v 1 + v 2 + v 3)
    (P : CircleParams) {e : ℝ} (he : 0 < e) (he' : e ≤ 1 / 1000) :
    ∃ D : ℝ, 0 < D ∧ ∀ N : ℝ, 1 ≤ N → P.U N ≤ N ^ e →
      ∀ Q : ℝ, paramX N ≤ Q → Q < paramM N → ∀ p ∈ familyPairs v P N,
        ((hits v (familyPairs v P N) p (2 * boxCutoff e P N Q)).card : ℝ) ≤
          D * N ^ (5 * e) * paramT N * (Q / paramX N) := by
  obtain ⟨C, hC, h⟩ := prop5_14_pairs_of_cone v hv P.C e he
  refine ⟨C * (4 ^ e * 20), by positivity, fun N hN hU Q hQ hM p hp => ?_⟩
  obtain ⟨h1, h2, h3⟩ := boxSize hN he hU hQ hM
  have hh := h (P.T₁ N) (familyPairs v P N) (fun _ ha => mem_familyPairs.mp ha)
    p hp (2 * boxCutoff e P N Q) (by omega)
  rw [show P.T₁ N * P.T₁ N ^ P.C = paramT N from P.T₁_mul_T₂ (zero_le_one.trans hN)] at hh
  have twice {L : ℕ} {Y : ℝ} (hl : (L : ℝ) ≤ 2 * (N ^ e) ^ 2 * Y) :
      ((2 * L : ℕ) : ℝ) ≤ 4 * (N ^ e) ^ 2 * Y := by
    rw [Nat.cast_mul, Nat.cast_ofNat]
    exact (mul_le_mul_of_nonneg_left hl (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)
  have hscale := hitScale hN he he' (twice h2) (twice h3)
  rw [mul_assoc C] at hh
  exact hh.trans ((mul_le_mul_of_nonneg_left hscale hC.le).trans_eq (by ring))

private theorem matchSlice {v : Fin 4 → ℤ} {P : CircleParams} {N Q e D C : ℝ}
    {u q : ℕ} {p : Gamma × Gamma} (hN : 1 ≤ N)
    (hQ : paramX N ≤ Q) (hD : 0 < D) (hC : 0 < C)
    (hc : ((hits v (familyPairs v P N) p (2 * boxCutoff e P N Q)).card : ℝ) ≤
      D * N ^ (5 * e) * paramT N * (Q / paramX N))
    {W : ℝ} (hW : 0 ≤ W)
    (hs : ∀ p' ∈ familyPairs v P N, ∀ n m n' m' : ℤ, dualEqPred v u q p p' n m n' m' →
      ‖SsumEff q u (tag v p) (tag v p') n m n' m'‖ ≤ C * N ^ (e / 2) * W / Q) :
    paramX N * sliceSum v P N (boxCutoff e P N Q) u q p (dualEqPred v) ≤
      W * (C * D * N ^ (5 * e + 1 / 100 + e / 2)) := by
  have h0 : 0 < N := by linarith
  have hx : 0 < paramX N := Real.rpow_pos_of_pos h0 _
  have hq := hx.trans_le hQ
  have hb : 0 ≤ C * N ^ (e / 2) * W / Q := by positivity
  have h := matchCount v P N (boxCutoff e P N Q) u q p hb hs
  refine (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_right hc hb)) hx.le).trans_eq ?_
  rw [Real.rpow_add h0, Real.rpow_add h0, paramT]
  field_simp

end MatchingDual

/-- Paper: §9, Proposition 9.4, eq. (9.12), p. 51.
Diagonal matching-dual minor-arc bound: for any primitive positive null quadruple `v`
(Deviation: E-207) and any `P : CircleParams`, there exist $\eta > 0$ and $C > 0$ (uniform in
$Q \in [X, M)$ and independent of $\Upsilon$) such that for every smooth weight $\Upsilon$, all
sufficiently large $N$, and all $X \le Q < M$:
$$\mathcal{I}_Q^{(=, =)} \le C N T^{2(\delta - 1)} N^{-\eta}.$$
Deviation: E-902. Explicitly restores the standing Section 9 lower bound $X \le Q$ (omitted
from the printed statement "Assuming $Q < XT$", yet required to invoke Lemma 9.1). -/
theorem prop9_4 (v : Fin 4 → ℤ)
    (hv : descartesForm v = 0 ∧ IsPrimitiveQuadruple v ∧ 0 < v 0 + v 1 + v 2 + v 3)
    (P : Sec3.CircleParams) :
    ∃ η : ℝ, 0 < η ∧ ∃ C : ℝ, 0 < C ∧
      ∀ Υ : Sec3.SmoothWeight, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        ∀ Q : ℝ, Sec3.paramX N ≤ Q → Q < Sec3.paramM N →
          IQEqEq v Υ P N Q ≤
            C * (N : ℝ) * Sec3.paramT N ^ (2 * (Sec3.delta - 1)) * (N : ℝ) ^ (-η) := by
  let e := (Sec3.delta - 1) / 1000
  have he : 0 < e := by dsimp [e]; linarith [Sec3.one_lt_delta]
  have he' : e ≤ 1 / 1000 := by dsimp [e]; linarith [Sec3.delta_lt_two]
  have hub : ∀ N : ℝ, 1 ≤ N → P.U N ≤ N ^ e := by
    intro N hN
    exact (scaleU P hN).2.1.trans (Real.rpow_le_rpow_of_exponent_le hN
      (by dsimp [e]; linarith [Sec3.one_lt_delta]))
  obtain ⟨K, hK, hsize⟩ := formSize v P
  obtain ⟨C, hC, hs⟩ := SsumEff_bound_5_7
  obtain ⟨D, hD, hits⟩ := hitEstimate v hv P he he'
  have hd := divisorCost_pos hK he
  let z := 5 * e + 1 / 100 + e / 2
  refine finishArc v P (z := z + e) he (by dsimp [z, e]; linarith [Sec3.one_lt_delta])
    (by linarith) hub (dualEqPred v) (D := divisorCost K e * (C * D)) (by positivity) ?_
  intro N hn Q hQ hM u hu p hp
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast hn
  have hv₁ := occurs_valid_of_cone hv (Sec3.mem_familyPairs.mp hp)
  have hw := gcdAverage hN hQ he hv₁.2.2.1 (hsize _ hn p hp).1 u
  have hu' := (Finset.mem_Ico.mp hu).1
  have hu4 : (u : ℝ) ^ 4 ≤ (N : ℝ) ^ (e / 2) := by
    have hU := (Nat.lt_ceil.mp (Finset.mem_Ico.mp hu).2).le.trans (scaleU P hN).2.1
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hU 4).trans ?_
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg N)]
    apply Real.rpow_le_rpow_of_exponent_le hN
    dsimp [e]
    linarith [Sec3.one_lt_delta]
  refine sumSlices hN hu' hd (by positivity) hw (dualEqPred v) ?_
  intro q hq
  refine matchSlice hN hQ hD hC (hits _ hN (hub _ hN) Q hQ hM p hp) (Nat.cast_nonneg _) ?_
  intro p' hp' n m n' m' heq
  have hv₂ := occurs_valid_of_cone hv (Sec3.mem_familyPairs.mp hp')
  obtain ⟨hq1, hqQ, _⟩ := denomBounds hN hQ hq
  exact (hs q u hq1 hu' _ _ hv₁ hv₂ n m n' m').trans (matchFactor hN hQ hqQ hu' hu4 hC heq.1)

/-! ### 4. Theorem 9.5 (p. 51) — proved directly from Propositions 9.2–9.4 -/

/-- Paper: §9, Theorem 9.5, p. 51.
Minor arcs III bound: for any primitive positive null quadruple `v` (covering `swapCoord j v₀`
for all `j : Fin 4`, Deviation: E-207) and any `P : CircleParams`, there exist $\eta > 0$ and
$C > 0$ (uniform in $Q \in [X, M)$ and matching `Apollonian.Sec3.arcBounds`'s quantifier order)
such that for every smooth weight $\Upsilon$, all sufficiently large $N$, and all $X \le Q < M$:
$$\mathcal{I}_Q \le C N T^{2(\delta - 1)} N^{-\eta}.$$
Proved directly from `IQ_le_IQEq_add_IQNe` (eq. (9.5)), `IQEq_le_IQEqEq_add_IQEqNe` (eq. (9.9)),
`prop9_2`, `prop9_3`, and `prop9_4`. -/
theorem theorem9_5 (v : Fin 4 → ℤ)
    (hv : descartesForm v = 0 ∧ IsPrimitiveQuadruple v ∧ 0 < v 0 + v 1 + v 2 + v 3)
    (P : Sec3.CircleParams) :
    ∃ η : ℝ, 0 < η ∧ ∃ C : ℝ, 0 < C ∧
      ∀ Υ : Sec3.SmoothWeight, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        ∀ Q : ℝ, Sec3.paramX N ≤ Q → Q < Sec3.paramM N →
          Sec3.IQ v Υ P N Q ≤
            C * (N : ℝ) * Sec3.paramT N ^ (2 * (Sec3.delta - 1)) * (N : ℝ) ^ (-η) := by
  obtain ⟨η₂, hη₂, C₂, hC₂, h92⟩ := prop9_2 v hv P
  obtain ⟨η₃, hη₃, C₃, hC₃, h93⟩ := prop9_3 v hv P
  obtain ⟨η₄, hη₄, C₄, hC₄, h94⟩ := prop9_4 v hv P
  refine ⟨min η₂ (min η₃ η₄), lt_min hη₂ (lt_min hη₃ hη₄),
    C₂ + C₃ + C₄, by linarith, fun Υ => ?_⟩
  obtain ⟨N₂, hN₂, h2⟩ := h92 Υ
  obtain ⟨N₃, hN₃, h3⟩ := h93 Υ
  obtain ⟨N₄, hN₄, h4⟩ := h94 Υ
  refine ⟨max N₂ (max N₃ N₄), le_trans hN₂ (le_max_left _ _), fun N hN Q hXQ hQM => ?_⟩
  have hN2 : N₂ ≤ N := le_trans (le_max_left _ _) hN
  have hN3 : N₃ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN4 : N₄ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have h1N : (1 : ℝ) ≤ (N : ℝ) := by
    have : 1 ≤ N := le_trans hN₂ hN2
    exact_mod_cast this
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le zero_lt_one h1N
  have h1Q : 1 ≤ Q := by
    have h1X : (1 : ℝ) ≤ Sec3.paramX N := by
      unfold Sec3.paramX
      exact Real.one_le_rpow h1N (by norm_num)
    exact le_trans h1X hXQ
  have hsplit1 := IQ_le_IQEq_add_IQNe v Υ P hNpos h1Q
  have hsplit2 := IQEq_le_IQEqEq_add_IQEqNe v Υ P (le_of_lt hNpos) Q
  have hb2 := h2 N hN2 Q hXQ hQM
  have hb3 := h3 N hN3 Q hXQ hQM
  have hb4 := h4 N hN4 Q hXQ hQM
  set η := min η₂ (min η₃ η₄)
  have hp2 : (N : ℝ) ^ (-η₂) ≤ (N : ℝ) ^ (-η) :=
    Real.rpow_le_rpow_of_exponent_le h1N (neg_le_neg (min_le_left _ _))
  have hp3 : (N : ℝ) ^ (-η₃) ≤ (N : ℝ) ^ (-η) :=
    Real.rpow_le_rpow_of_exponent_le h1N (neg_le_neg (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hp4 : (N : ℝ) ^ (-η₄) ≤ (N : ℝ) ^ (-η) :=
    Real.rpow_le_rpow_of_exponent_le h1N (neg_le_neg (le_trans (min_le_right _ _) (min_le_right _ _)))
  have hscale : 0 ≤ (N : ℝ) * Sec3.paramT N ^ (2 * (Sec3.delta - 1)) := by
    unfold Sec3.paramT
    positivity
  have h2' : IQNe v Υ P N Q ≤
      C₂ * (N : ℝ) * Sec3.paramT N ^ (2 * (Sec3.delta - 1)) * (N : ℝ) ^ (-η) := by
    calc IQNe v Υ P N Q
        ≤ C₂ * ((N : ℝ) * Sec3.paramT N ^ (2 * (Sec3.delta - 1))) * (N : ℝ) ^ (-η₂) := by
          linarith
      _ ≤ C₂ * ((N : ℝ) * Sec3.paramT N ^ (2 * (Sec3.delta - 1))) * (N : ℝ) ^ (-η) :=
          mul_le_mul_of_nonneg_left hp2 (mul_nonneg (le_of_lt hC₂) hscale)
      _ = C₂ * (N : ℝ) * Sec3.paramT N ^ (2 * (Sec3.delta - 1)) * (N : ℝ) ^ (-η) := by ring
  have h3' : IQEqNe v Υ P N Q ≤
      C₃ * (N : ℝ) * Sec3.paramT N ^ (2 * (Sec3.delta - 1)) * (N : ℝ) ^ (-η) := by
    calc IQEqNe v Υ P N Q
        ≤ C₃ * ((N : ℝ) * Sec3.paramT N ^ (2 * (Sec3.delta - 1))) * (N : ℝ) ^ (-η₃) := by
          linarith
      _ ≤ C₃ * ((N : ℝ) * Sec3.paramT N ^ (2 * (Sec3.delta - 1))) * (N : ℝ) ^ (-η) :=
          mul_le_mul_of_nonneg_left hp3 (mul_nonneg (le_of_lt hC₃) hscale)
      _ = C₃ * (N : ℝ) * Sec3.paramT N ^ (2 * (Sec3.delta - 1)) * (N : ℝ) ^ (-η) := by ring
  have h4' : IQEqEq v Υ P N Q ≤
      C₄ * (N : ℝ) * Sec3.paramT N ^ (2 * (Sec3.delta - 1)) * (N : ℝ) ^ (-η) := by
    calc IQEqEq v Υ P N Q
        ≤ C₄ * ((N : ℝ) * Sec3.paramT N ^ (2 * (Sec3.delta - 1))) * (N : ℝ) ^ (-η₄) := by
          linarith
      _ ≤ C₄ * ((N : ℝ) * Sec3.paramT N ^ (2 * (Sec3.delta - 1))) * (N : ℝ) ^ (-η) :=
          mul_le_mul_of_nonneg_left hp4 (mul_nonneg (le_of_lt hC₄) hscale)
      _ = C₄ * (N : ℝ) * Sec3.paramT N ^ (2 * (Sec3.delta - 1)) * (N : ℝ) ^ (-η) := by ring
  linarith

/-- Paper: §9, Theorem 9.5, p. 51 (specialized to `swapCoord j v₀` for `Sec3.by_arcs`,
Deviation: E-207). -/
theorem theorem9_5_swapCoord (v₀ : Fin 4 → ℤ) (hv₀ : IsPrimitiveRootQuadruple v₀)
    (j : Fin 4) (P : Sec3.CircleParams) :
    ∃ η : ℝ, 0 < η ∧ ∃ C : ℝ, 0 < C ∧
      ∀ Υ : Sec3.SmoothWeight, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        ∀ Q : ℝ, Sec3.paramX N ≤ Q → Q < Sec3.paramM N →
          Sec3.IQ (Sec3.swapCoord j v₀) Υ P N Q ≤
            C * (N : ℝ) * Sec3.paramT N ^ (2 * (Sec3.delta - 1)) * (N : ℝ) ^ (-η) :=
  theorem9_5 (Sec3.swapCoord j v₀) (isPosPrimNull_swapCoord v₀ hv₀ j) P

/-! ### 5. Joint non-vacuity and nonzero witnesses -/

section WitnessHelpers

private theorem Sf_sumSq_two_two_one :
    Sec5b.Sf Sec5b.sumSqForm.form 2 1 2 1 = 0 := by
  unfold Sec5b.Sf Sec5b.sumSqForm Sec5b.BinaryQuadForm.eval eqChar eChar
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num
  have h1 : (2 : ℂ) * Real.pi * Complex.I * (3 / 2) =
      Real.pi * Complex.I + 2 * Real.pi * Complex.I := by ring
  have h2 : (2 : ℂ) * Real.pi * Complex.I * (5 / 2) =
      Real.pi * Complex.I + (2 * Real.pi * Complex.I + 2 * Real.pi * Complex.I) := by ring
  rw [h1, h2, Complex.exp_add, Complex.exp_add, Complex.exp_add,
    Complex.exp_two_pi_mul_I, Complex.exp_pi_mul_I]
  norm_num

private theorem exists_pos_smoothWeight (Υ : Sec3.SmoothWeight) :
    ∃ x₀ : ℝ, 1 ≤ x₀ ∧ x₀ ≤ 2 ∧ 0 < Υ x₀ := by
  by_contra h
  push Not at h
  have hzero : ∀ x : ℝ, Υ x = 0 := by
    intro x
    by_cases hx : x ∈ Set.Icc (1 : ℝ) 2
    · exact le_antisymm (h x hx.1 hx.2) (Υ.nonneg x)
    · have hnt : x ∉ tsupport Υ.toFun := fun hmem => hx (Υ.tsupport_subset hmem)
      have hns : x ∉ Function.support Υ.toFun := fun hmem => hnt (subset_tsupport _ hmem)
      simpa [Function.mem_support] using hns
  have hint : ∫ x : ℝ, Υ.toFun x = 0 := by
    simp [show Υ.toFun = fun _ => 0 from funext hzero]
  linarith [Υ.integral_eq_one]

private theorem smoothWeight_eq_zero_of_not_mem (Υ : Sec3.SmoothWeight) {x : ℝ}
    (hx : x ∉ Set.Icc (1 : ℝ) 2) : Υ x = 0 := by
  have hnt : x ∉ tsupport Υ.toFun := fun hmem => hx (Υ.tsupport_subset hmem)
  have hns : x ∉ Function.support Υ.toFun := fun hmem => hnt (subset_tsupport _ hmem)
  simpa [Function.mem_support] using hns

private theorem S2_mul_S1_mem_Gamma : S2Unit * S1Unit ∈ Gamma := by
  rw [mem_Gamma_iff]
  refine ⟨Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
    (Subgroup.subset_closure (by simp)), ?_⟩
  show Matrix.det (S2 * S1) = 1
  rw [Matrix.det_mul, det_S2, det_S1]
  norm_num

private def fig1S2S1 : Gamma :=
  ⟨S2Unit * S1Unit, S2_mul_S1_mem_Gamma⟩

private theorem fig1_S2S1_ofGamma_eq :
    Sec5b.ShiftedQuadForm.ofGamma fig1Root fig1S2S1 = ⟨⟨554, 279, 185⟩, 157⟩ := by
  ext <;> decide

private theorem fig1_S2S1_isValid :
    (Sec5b.ShiftedQuadForm.ofGamma fig1Root fig1S2S1).IsValid := by
  rw [fig1_S2S1_ofGamma_eq]
  refine ⟨?_, by decide, by decide, by decide⟩
  unfold Sec5b.BinaryQuadForm.IsPrimitive
  decide

private theorem norm_figS2S1 : frobNormInt fig1S2S1.val.val = 10 := by
  have hm : fig1S2S1.val.val =
      Matrix.of ![![-1, 2, 2, 2], ![-2, 3, 6, 6], ![0, 0, 1, 0], ![0, 0, 0, 1]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  rw [hm]
  unfold frobNormInt frobNorm frobNormSq
  rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by norm_num)]
  norm_num [Fin.sum_univ_succ]

private theorem occFigS2S1 (D : ℝ) (hD : 3 ≤ D) :
    Sec5b.occurs fig1Root D (6 ^ D⁻¹) (1, fig1S2S1) := by
  have pos : 0 < D := by linarith
  have h : 1 < (6 : ℝ) ^ D⁻¹ := Real.one_lt_rpow (by norm_num) (by positivity)
  have h' : (6 : ℝ) ^ D⁻¹ < 2 := by
    apply (Real.rpow_inv_lt_iff_of_pos (by norm_num) (by norm_num) pos).mpr
    exact lt_of_lt_of_le (b := (2 : ℝ) ^ (3 : ℝ)) (by rw [Real.rpow_ofNat]; norm_num)
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hD)
  simp only [Sec5b.occurs, Sec5b.tag, one_mul, fig1_S2S1_ofGamma_eq, Sec5b.norm_id, norm_figS2S1,
    Real.rpow_inv_rpow (by norm_num : (0 : ℝ) ≤ 6) pos.ne', Set.mem_Ioo]
  norm_num
  repeat' apply And.intro
  all_goals linarith

private theorem one_fig1S2S1_mem_familyPairs (P : Sec3.CircleParams) (hC : P.C = 4) :
    ((1 : Gamma), fig1S2S1) ∈ Sec3.familyPairs fig1Root P ((6 : ℝ) ^ (125 : ℕ)) := by
  rw [Sec3.mem_familyPairs, hC]
  have hT : P.T₁ ((6 : ℝ) ^ (125 : ℕ)) = (6 : ℝ) ^ (4 : ℝ)⁻¹ := by
    unfold Sec3.CircleParams.T₁ Sec3.paramT
    rw [hC, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [hT]
  exact occFigS2S1 4 (by norm_num)

private theorem eqChar_intCast_eq_stdAddChar (q : ℕ) [NeZero q] (z : ℤ) :
    eqChar q z = ZMod.stdAddChar (z : ZMod q) := by
  rw [ZMod.stdAddChar_coe, eqChar, eChar]
  congr 1
  push_cast
  ring

private theorem sum_range_eq_sum_zmod (q : ℕ) [NeZero q] (g : ZMod q → ℂ) :
    ∑ k ∈ Finset.range q, g (k : ZMod q) = ∑ k : ZMod q, g k := by
  refine Finset.sum_bij (fun k _ => (k : ZMod q)) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro a ha b hb hab
    rw [Finset.mem_range] at ha hb
    have hv := congrArg ZMod.val hab
    rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv
  · intro y _
    exact ⟨y.val, Finset.mem_range.mpr (ZMod.val_lt y), ZMod.natCast_zmod_val y⟩
  · intro _ _
    rfl

private theorem sum_zmod_sq_eq_gaussSum {q : ℕ} [Fact q.Prime] (hq2 : q ≠ 2)
    (ψ : AddChar (ZMod q) ℂ) (hψ : ψ ≠ 1) :
    ∑ u : ZMod q, ψ (u ^ 2) =
      gaussSum ((quadraticChar (ZMod q)).ringHomComp (Int.castRingHom ℂ)) ψ := by
  have hchar : ringChar (ZMod q) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hq2
  have hfib :
      ∑ u : ZMod q, ψ (u ^ 2) =
        ∑ t : ZMod q, ∑ u ∈ Finset.univ.filter (fun u : ZMod q => u ^ 2 = t), ψ (u ^ 2) := by
    rw [← Finset.sum_fiberwise (Finset.univ : Finset (ZMod q)) (fun u => u ^ 2) (fun u => ψ (u ^ 2))]
  rw [hfib]
  have hterm : ∀ t : ZMod q,
      ∑ u ∈ Finset.univ.filter (fun u : ZMod q => u ^ 2 = t), ψ (u ^ 2) =
        (((quadraticChar (ZMod q) t : ℤ) : ℂ) + 1) * ψ t := by
    intro t
    have hcongr :
        ∑ u ∈ Finset.univ.filter (fun u : ZMod q => u ^ 2 = t), ψ (u ^ 2) =
          ∑ _u ∈ Finset.univ.filter (fun u : ZMod q => u ^ 2 = t), ψ t :=
      Finset.sum_congr rfl fun u hu => by
        rw [(Finset.mem_filter.mp hu).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hset : Finset.univ.filter (fun u : ZMod q => u ^ 2 = t) = {u : ZMod q | u ^ 2 = t}.toFinset := by
      ext u
      simp
    rw [hset]
    have hcard := quadraticChar_card_sqrts hchar t
    have hcast : (({u : ZMod q | u ^ 2 = t}.toFinset.card : ℕ) : ℂ) =
        ((quadraticChar (ZMod q) t + 1 : ℤ) : ℂ) := by
      exact_mod_cast hcard
    simpa [Int.cast_add, Int.cast_one] using hcast
  simp_rw [hterm, add_mul, one_mul, Finset.sum_add_distrib]
  have hzero : ∑ t : ZMod q, ψ t = 0 := AddChar.sum_eq_zero_of_ne_one hψ
  rw [hzero, add_zero]
  rfl

private theorem Sf_prime_zero_zero (f : Sec5b.BinaryQuadForm) {q : ℕ} [Fact q.Prime]
    (hq2 : q ≠ 2) (a : ℤ) (hdet : f.det = a ^ 2)
    (c : ℤ) (hc : (c : ZMod q) ≠ 0) (hA : (f.A : ZMod q) ≠ 0) (ha : (a : ZMod q) ≠ 0) :
    Sec5b.Sf f q c 0 0 = ((quadraticChar (ZMod q) (-1) : ℤ) : ℂ) / (q : ℂ) := by
  have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero
  have hchar : ringChar (ZMod q) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hq2
  unfold Sec5b.Sf
  have hsum1 :
      ∑ k ∈ Finset.range q, ∑ l ∈ Finset.range q,
        eqChar q (c * f.eval (k : ℤ) (l : ℤ) + 0 * (k : ℤ) + 0 * (l : ℤ)) =
      ∑ k : ZMod q, ∑ l : ZMod q,
        ZMod.stdAddChar
          ((c : ZMod q) * ((f.A : ZMod q) * k ^ 2 + 2 * (f.B : ZMod q) * k * l + (f.C : ZMod q) * l ^ 2)) := by
    simp_rw [zero_mul, add_zero, eqChar_intCast_eq_stdAddChar]
    trans ∑ k ∈ Finset.range q, ∑ l : ZMod q,
        ZMod.stdAddChar
          ((c : ZMod q) * ((f.A : ZMod q) * (k : ZMod q) ^ 2 +
            2 * (f.B : ZMod q) * (k : ZMod q) * l + (f.C : ZMod q) * l ^ 2))
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [← sum_range_eq_sum_zmod q]
      refine Finset.sum_congr rfl fun l _ => ?_
      congr 1
      unfold Sec5b.BinaryQuadForm.eval
      push_cast
      ring
    · exact sum_range_eq_sum_zmod q (fun k : ZMod q => ∑ l : ZMod q,
        ZMod.stdAddChar
          ((c : ZMod q) * ((f.A : ZMod q) * k ^ 2 +
            2 * (f.B : ZMod q) * k * l + (f.C : ZMod q) * l ^ 2)))
  rw [hsum1, ← Fintype.sum_prod_type']
  set A : ZMod q := (f.A : ZMod q)
  set B : ZMod q := (f.B : ZMod q)
  set C : ZMod q := (f.C : ZMod q)
  set a' : ZMod q := (a : ZMod q)
  have hdet_mod : A * C - B ^ 2 = a' ^ 2 := by
    have h := congrArg (Int.cast (R := ZMod q)) hdet
    unfold Sec5b.BinaryQuadForm.det at h
    simpa [A, B, C, a'] using h
  have hquad : ∀ k l : ZMod q,
      A * k ^ 2 + 2 * B * k * l + C * l ^ 2 =
        A⁻¹ * ((A * k + B * l) ^ 2 + (a' * l) ^ 2) := by
    intro k l
    apply mul_left_cancel₀ hA
    rw [← mul_assoc, mul_inv_cancel₀ hA, one_mul]
    linear_combination l ^ 2 * hdet_mod
  let e : ZMod q × ZMod q ≃ ZMod q × ZMod q :=
    { toFun := fun p => (A * p.1 + B * p.2, a' * p.2)
      invFun := fun p => (A⁻¹ * (p.1 - B * (a'⁻¹ * p.2)), a'⁻¹ * p.2)
      left_inv := fun p => by
        ext <;> dsimp only
        · field_simp [hA, ha]; ring
        · field_simp [ha]
      right_inv := fun p => by
        ext <;> dsimp only
        · field_simp [hA, ha]; ring
        · field_simp [ha] }
  set ψ : AddChar (ZMod q) ℂ := (ZMod.stdAddChar (N := q)).mulShift ((c : ZMod q) * A⁻¹)
  have hsum2 :
      ∑ p : ZMod q × ZMod q,
        ZMod.stdAddChar ((c : ZMod q) * (A * p.1 ^ 2 + 2 * B * p.1 * p.2 + C * p.2 ^ 2)) =
      (∑ u : ZMod q, ψ (u ^ 2)) ^ 2 := by
    have hrew :
        ∑ p : ZMod q × ZMod q,
          ZMod.stdAddChar ((c : ZMod q) * (A * p.1 ^ 2 + 2 * B * p.1 * p.2 + C * p.2 ^ 2)) =
        ∑ p : ZMod q × ZMod q, ψ ((e p).1 ^ 2) * ψ ((e p).2 ^ 2) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hquad p.1 p.2]
      simp only [ψ, e, Equiv.coe_fn_mk, AddChar.mulShift_apply, ← AddChar.map_add_eq_mul]
      congr 1
      ring
    rw [hrew, Equiv.sum_comp e (fun uv : ZMod q × ZMod q => ψ (uv.1 ^ 2) * ψ (uv.2 ^ 2)),
      Fintype.sum_prod_type, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
  rw [hsum2]
  have hcoeff_ne : (c : ZMod q) * A⁻¹ ≠ 0 := mul_ne_zero hc (inv_ne_zero hA)
  have hψ_ne : ψ ≠ 1 := ZMod.isPrimitive_stdAddChar q hcoeff_ne
  have hψ_prim : ψ.IsPrimitive := AddChar.IsPrimitive.of_ne_one hψ_ne
  rw [sum_zmod_sq_eq_gaussSum hq2 ψ hψ_ne]
  set χ : MulChar (ZMod q) ℂ := (quadraticChar (ZMod q)).ringHomComp (Int.castRingHom ℂ)
  have hχ_ne : χ ≠ 1 := by
    obtain ⟨u, hu⟩ := quadraticChar_exists_neg_one' hchar
    intro h1
    have hval := DFunLike.ext_iff.mp h1 (u : ZMod q)
    simp only [χ, MulChar.ringHomComp_apply, hu, MulChar.one_apply u.isUnit,
      eq_intCast, Int.cast_neg, Int.cast_one] at hval
    norm_num at hval
  have hχ_quad : χ.IsQuadratic := (quadraticChar_isQuadratic (ZMod q)).comp _
  rw [gaussSum_sq hχ_ne hχ_quad hψ_prim, ZMod.card]
  simp only [χ, MulChar.ringHomComp_apply, eq_intCast]
  field_simp [hq_ne]

private theorem SsumEff_prime_one_zero {q : ℕ} [Fact q.Prime] (hq2 : q ≠ 2)
    (F G : Sec5b.ShiftedQuadForm) (hF : F.IsValid) (hG : G.IsValid)
    (hFA : (F.form.A : ZMod q) ≠ 0) (hFa : (F.shift : ZMod q) ≠ 0)
    (hGA : (G.form.A : ZMod q) ≠ 0) (hGa : (G.shift : ZMod q) ≠ 0)
    (hdiff : ((G.shift - F.shift : ℤ) : ZMod q) ≠ 0) :
    SsumEff q 1 F G 0 0 0 0 = -(1 : ℂ) / (q : ℂ) ^ 2 := by
  have hqp : q.Prime := Fact.out
  have hq1 : 1 ≤ q := hqp.one_le
  have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hqp.ne_zero
  have hq_odd : Odd q := hqp.odd_of_ne_two hq2
  have hq0 : q0Val q 1 = q := by
    unfold q0Val qTilde
    simp
  have hu0 : u0Val q 1 = 1 := by
    unfold u0Val qTilde
    simp
  have hnotEven1 : ¬ Even (1 : ℕ) := by decide
  have h4ne : (4 : ZMod q) ≠ 0 := by
    have h2ne : (2 : ZMod q) ≠ 0 := by
      intro h2
      have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h2)
      have hle : q ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
      have hge : 2 ≤ q := hqp.two_le
      omega
    have h4eq : (4 : ZMod q) = (2 : ZMod q) * (2 : ZMod q) := by norm_num
    rw [h4eq]
    exact mul_ne_zero h2ne h2ne
  rw [SsumEff_eq_sum_SfEff q 1 hq1 le_rfl F G 0 0 0 0]
  have hterm : ∀ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
      SfEff F.form q 1 (r : ℤ) 0 0 *
        starRingEnd ℂ (SfEff G.form q 1 (r : ℤ) 0 0) *
        eqChar q ((r : ℤ) * (G.shift - F.shift)) =
      (1 / (q : ℂ) ^ 2) * ZMod.stdAddChar (((G.shift - F.shift : ℤ) : ZMod q) * (r : ZMod q)) := by
    intro r hr
    rw [Finset.mem_filter] at hr
    have hr_ne : (r : ZMod q) ≠ 0 := by
      intro h0
      have hdvd : q ∣ r := (ZMod.natCast_eq_zero_iff r q).mp h0
      have hq1' : q ∣ Nat.gcd r q := Nat.dvd_gcd hdvd dvd_rfl
      rw [hr.2.gcd_eq_one] at hq1'
      exact hqp.not_dvd_one hq1'
    have hrc4 : (((r : ℤ) * (4 * (1 : ℤ)) : ℤ) : ZMod q) ≠ 0 := by
      push_cast
      exact mul_ne_zero hr_ne h4ne
    have hSfF : SfEff F.form q 1 (r : ℤ) 0 0 =
        ((quadraticChar (ZMod q) (-1) : ℤ) : ℂ) / (q : ℂ) := by
      simp only [SfEff, hnotEven1, hq0, hq_odd, hu0, ↓reduceIte, Nat.cast_one]
      simpa using Sf_prime_zero_zero F.form hq2 F.shift hF.2.2.2 ((r : ℤ) * (4 * 1)) hrc4 hFA hFa
    have hSfG : SfEff G.form q 1 (r : ℤ) 0 0 =
        ((quadraticChar (ZMod q) (-1) : ℤ) : ℂ) / (q : ℂ) := by
      simp only [SfEff, hnotEven1, hq0, hq_odd, hu0, ↓reduceIte, Nat.cast_one]
      simpa using Sf_prime_zero_zero G.form hq2 G.shift hG.2.2.2 ((r : ℤ) * (4 * 1)) hrc4 hGA hGa
    have hsq : ((quadraticChar (ZMod q) (-1) : ℤ) : ℂ) ^ 2 = 1 := by
      have h1 : quadraticChar (ZMod q) (-1) ^ 2 = 1 :=
        quadraticChar_sq_one (neg_ne_zero.mpr one_ne_zero)
      exact_mod_cast h1
    rw [hSfF, hSfG, eqChar_intCast_eq_stdAddChar]
    simp only [map_div₀, map_intCast, map_natCast]
    have hmul :
        (((quadraticChar (ZMod q) (-1) : ℤ) : ℂ) / (q : ℂ)) *
          (((quadraticChar (ZMod q) (-1) : ℤ) : ℂ) / (q : ℂ)) =
        1 / (q : ℂ) ^ 2 := by
      rw [div_mul_div_comm, ← sq, ← sq, hsq]
    rw [hmul]
    congr 1
    congr 1
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hfilt : (Finset.range q).filter (fun r => Nat.Coprime r q) = (Finset.range q).erase 0 := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase]
    constructor
    · rintro ⟨hlt, hcop⟩
      refine ⟨?_, hlt⟩
      rintro rfl
      rw [Nat.coprime_zero_left] at hcop
      exact hqp.ne_one hcop
    · rintro ⟨hne, hlt⟩
      refine ⟨hlt, (hqp.coprime_iff_not_dvd.mpr ?_).symm⟩
      intro hdvd
      exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd) (not_le_of_gt hlt)
  rw [hfilt]
  set ψ : AddChar (ZMod q) ℂ :=
    (ZMod.stdAddChar (N := q)).mulShift ((G.shift - F.shift : ℤ) : ZMod q)
  have hfull : ∑ r ∈ Finset.range q, ψ (r : ZMod q) = 0 := by
    rw [sum_range_eq_sum_zmod q ψ]
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q hdiff)
  have h0mem : (0 : ℕ) ∈ Finset.range q := Finset.mem_range.mpr hqp.pos
  have hsplit := Finset.add_sum_erase (Finset.range q) (fun r => ψ (r : ZMod q)) h0mem
  simp only [Nat.cast_zero, AddChar.map_zero_eq_one] at hsplit
  have hsum_neg1 : ∑ r ∈ (Finset.range q).erase 0, ψ (r : ZMod q) = -1 := by
    rw [hfull] at hsplit
    exact eq_neg_of_add_eq_zero_right hsplit
  have hsum_eq :
      ∑ r ∈ (Finset.range q).erase 0,
        ZMod.stdAddChar (((G.shift - F.shift : ℤ) : ZMod q) * (r : ZMod q)) = -1 :=
    hsum_neg1
  rw [hsum_eq]
  ring

private theorem lambdaFOdd_one_eq_sum (f : Sec5b.BinaryQuadForm) (Υ : Sec3.SmoothWeight)
    {X : ℝ} (hX : 0 < X) (β : ℝ) :
    lambdaFOdd f Υ X β 0 0 1 =
      ∑ xy ∈ Finset.Icc (0 : ℤ) ⌈X⌉ ×ˢ Finset.Icc (0 : ℤ) ⌈2 * X⌉,
        ((Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) : ℝ) : ℂ) *
          eChar (β * (f.eval (2 * xy.1) xy.2 : ℝ)) := by
  set g : ℤ × ℤ → ℂ := fun xy =>
    ((Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) : ℝ) : ℂ) *
      eChar (β * (f.eval (2 * xy.1) xy.2 : ℝ))
  have heq : lambdaFOdd f Υ X β 0 0 1 = ∑ᶠ xy : ℤ × ℤ, g xy := by
    unfold lambdaFOdd
    congr 1; ext xy
    simp [g, eChar]
  rw [heq]
  set S : Finset (ℤ × ℤ) := Finset.Icc (0 : ℤ) ⌈X⌉ ×ˢ Finset.Icc (0 : ℤ) ⌈2 * X⌉
  have hsupp : Function.support g ⊆ (S : Set (ℤ × ℤ)) := by
    intro xy hxy
    rw [Function.mem_support] at hxy
    have h1 : Υ (2 * (xy.1 : ℝ) / X) ≠ 0 := by
      intro h0; apply hxy; simp [g, h0]
    have h2 : Υ ((xy.2 : ℝ) / X) ≠ 0 := by
      intro h0; apply hxy; simp [g, h0]
    have hi1 : 2 * (xy.1 : ℝ) / X ∈ Set.Icc (1 : ℝ) 2 := by
      by_contra hc; exact h1 (smoothWeight_eq_zero_of_not_mem Υ hc)
    have hi2 : (xy.2 : ℝ) / X ∈ Set.Icc (1 : ℝ) 2 := by
      by_contra hc; exact h2 (smoothWeight_eq_zero_of_not_mem Υ hc)
    have hb1 : (0 : ℤ) ≤ xy.1 ∧ xy.1 ≤ ⌈X⌉ := by
      have hlo : (0 : ℝ) ≤ (xy.1 : ℝ) := by
        have := hi1.1; rw [le_div_iff₀ hX] at this; linarith
      have hhi : (xy.1 : ℝ) ≤ X := by
        have := hi1.2; rw [div_le_iff₀ hX] at this; linarith
      exact ⟨by exact_mod_cast hlo, Int.le_ceil_iff.mpr (by linarith)⟩
    have hb2 : (0 : ℤ) ≤ xy.2 ∧ xy.2 ≤ ⌈2 * X⌉ := by
      have hlo : (0 : ℝ) ≤ (xy.2 : ℝ) := by
        have := hi2.1; rw [le_div_iff₀ hX] at this; linarith
      have hhi : (xy.2 : ℝ) ≤ 2 * X := by
        have := hi2.2; rw [div_le_iff₀ hX] at this; linarith
      exact ⟨by exact_mod_cast hlo, Int.le_ceil_iff.mpr (by linarith)⟩
    exact Finset.mem_coe.mpr
      (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hb1, Finset.mem_Icc.mpr hb2⟩)
  exact finsum_eq_sum_of_support_subset g hsupp

private theorem continuous_lambdaFOdd_one (f : Sec5b.BinaryQuadForm) (Υ : Sec3.SmoothWeight)
    {X : ℝ} (hX : 0 < X) :
    Continuous (fun β : ℝ => lambdaFOdd f Υ X β 0 0 1) := by
  have heq : (fun β : ℝ => lambdaFOdd f Υ X β 0 0 1) =
      fun β : ℝ =>
        ∑ xy ∈ Finset.Icc (0 : ℤ) ⌈X⌉ ×ˢ Finset.Icc (0 : ℤ) ⌈2 * X⌉,
          ((Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) : ℝ) : ℂ) *
            eChar (β * (f.eval (2 * xy.1) xy.2 : ℝ)) :=
    funext fun β => lambdaFOdd_one_eq_sum f Υ hX β
  rw [heq]
  have hcont_sum : ∀ S : Finset (ℤ × ℤ),
      Continuous (fun β : ℝ =>
        ∑ xy ∈ S,
          ((Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) : ℝ) : ℂ) *
            eChar (β * (f.eval (2 * xy.1) xy.2 : ℝ))) := by
    intro S
    induction S using Finset.cons_induction with
    | empty => simpa using continuous_const
    | cons a s ha ih =>
      simp only [Finset.sum_cons]
      refine Continuous.add (Continuous.mul continuous_const ?_) ih
      unfold eChar
      exact Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)))
  exact hcont_sum _

private theorem zmod_natCast_ne_zero_of_lt_prime {q k : ℕ} [Fact q.Prime]
    (hk0 : 0 < k) (hklt : k < q) : (k : ZMod q) ≠ 0 := by
  intro h0
  have hdvd : q ∣ k := (ZMod.natCast_eq_zero_iff k q).mp h0
  exact absurd (Nat.le_of_dvd hk0 hdvd) (not_le_of_gt hklt)

private theorem lemma9_1RHS_pos_of_term (v : Fin 4 → ℤ) (P : Sec3.CircleParams)
    (N Q : ℝ) (L : ℕ)
    (Pred : ℕ → ℕ → (Gamma × Gamma) → (Gamma × Gamma) → ℤ → ℤ → ℤ → ℤ → Prop)
    (hpref : 0 < P.U N * Sec3.paramX N ^ 3 / (Q * Sec3.paramT N))
    {u q : ℕ} {n m n' m' : ℤ} {p p' : Gamma × Gamma}
    (hu : u ∈ Finset.Ico 1 ⌈P.U N⌉₊) (hq : q ∈ Finset.Ico ⌈Q⌉₊ ⌈2 * Q⌉₊)
    (hn : n ∈ Sec5b.symBox L) (hm : m ∈ Sec5b.symBox L)
    (hn' : n' ∈ Sec5b.symBox L) (hm' : m' ∈ Sec5b.symBox L)
    (hp : p ∈ Sec3.familyPairs v P N) (hp' : p' ∈ Sec3.familyPairs v P N)
    (hPred : Pred u q p p' n m n' m')
    (hS : SsumEff q u (Sec5b.tag v p) (Sec5b.tag v p') n m n' m' ≠ 0) :
    0 < lemma9_1RHS v P N Q L Pred := by
  classical
  unfold lemma9_1RHS
  refine mul_pos hpref ?_
  have hterm : ∀ (a b : ℕ) (c d : Gamma × Gamma) (e f g h : ℤ),
      0 ≤ (if Pred a b c d e f g h then
        ‖SsumEff b a (Sec5b.tag v c) (Sec5b.tag v d) e f g h‖ else 0) := by
    intro a b c d e f g h; split_ifs <;> positivity
  have hstep : ∀ {α : Type} {s : Finset α} {f : α → ℝ} (a : α),
      (∀ x ∈ s, 0 ≤ f x) → a ∈ s → 0 < f a → 0 < ∑ x ∈ s, f x :=
    fun a h0 ha hpos => lt_of_lt_of_le hpos (Finset.single_le_sum h0 ha)
  refine hstep u (fun u' _ => mul_nonneg (div_nonneg zero_le_one (pow_nonneg (Nat.cast_nonneg u') 4))
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => hterm _ _ _ _ _ _ _ _)) hu ?_
  have hu_pos : (0 : ℝ) < (u : ℝ) := by
    have : 1 ≤ u := (Finset.mem_Ico.mp hu).1
    exact_mod_cast (show 0 < u by omega)
  refine mul_pos (by positivity) ?_
  refine hstep q (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => hterm _ _ _ _ _ _ _ _) hq ?_
  refine hstep n (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      hterm _ _ _ _ _ _ _ _) hn ?_
  refine hstep m (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hterm _ _ _ _ _ _ _ _) hm ?_
  refine hstep n' (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => hterm _ _ _ _ _ _ _ _) hn' ?_
  refine hstep m' (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    hterm _ _ _ _ _ _ _ _) hm' ?_
  refine hstep p (fun _ _ => Finset.sum_nonneg fun _ _ => hterm _ _ _ _ _ _ _ _) hp ?_
  refine hstep p' (fun _ _ => hterm _ _ _ _ _ _ _ _) hp' ?_
  simp only [hPred, ↓reduceIte]
  exact norm_pos_iff.mpr hS

end WitnessHelpers

/-- Nonzero witness for `SsumEff` exercising all three parity branches simultaneously:
* even $u$ at $(q, u) = (1, 2)$;
* odd $u$, odd $q_0$ at $(q, u) = (1, 1)$;
* odd $u$, even $q_0$ at $(q, u) = (2, 1)$ (evaluating to $1/4 \neq 0$). -/
theorem SsumEff_nonzero_witness :
    SsumEff 1 2 Sec5b.sumSqForm Sec5b.sumSqForm 0 0 0 0 ≠ 0 ∧
    SsumEff 1 1 Sec5b.sumSqForm Sec5b.sumSqForm 0 0 0 0 ≠ 0 ∧
    SsumEff 2 1 Sec5b.sumSqForm Sec5b.sumSqForm 1 1 1 1 ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · have hq0 : q0Val 1 2 = 1 := by decide
    have he : Even (2 : ℕ) := ⟨1, rfl⟩
    simp only [SsumEff, he, ↓reduceIte, hq0, Sec5b.Ssum_one]
    exact one_ne_zero
  · have hq0 : q0Val 1 1 = 1 := by decide
    have hne : ¬ Even (1 : ℕ) := by decide
    have ho : Odd (1 : ℕ) := ⟨0, rfl⟩
    simp only [SsumEff, hne, hq0, ho, ↓reduceIte, Sec5b.Ssum_one]
    exact one_ne_zero
  · have hq0 : q0Val 2 1 = 2 := by decide
    have hu0 : u0Val 2 1 = 1 := by decide
    have hne : ¬ Even (1 : ℕ) := by decide
    have hno : ¬ Odd (2 : ℕ) := by decide
    simp only [SsumEff, hne, hq0, hno, hu0, ↓reduceIte]
    have hs11 : Sec5b.Sf Sec5b.sumSqForm.form 2 1 1 1 = 1 := Sec5b.Sf_two_eq_one Sec5b.sumSqForm.form
    have hs21 : Sec5b.Sf Sec5b.sumSqForm.form 2 1 2 1 = 0 := Sf_sumSq_two_two_one
    have hfilt : (Finset.range 2).filter (fun r => Nat.Coprime r 2) = {1} := by decide
    have heq2 : eqChar 2 0 = 1 := by simp [eqChar, eChar]
    simp only [Sec5b.Ssum, hfilt, Finset.sum_singleton, sub_self, mul_zero, heq2, mul_one,
      Nat.cast_one, one_mul, Nat.reduceDiv, show (1 : ℤ) + 1 = 2 by norm_num, hs11, hs21]
    norm_num

/-- Nonzero witness for `lambdaF` and `lambdaFOdd`: for every smooth weight `Υ : SmoothWeight`,
there exists $X > 0$ such that both `lambdaF` (at $u = 2$) and `lambdaFOdd` (at $u = 1$) are
strictly nonzero at $\beta = \xi = \eta = 0$. -/
theorem lambdaF_nonzero_witness (Υ : Sec3.SmoothWeight) :
    ∃ X : ℝ, 0 < X ∧
      lambdaF Sec5b.sumSqForm.form Υ X 0 0 0 2 ≠ 0 ∧
      lambdaFOdd Sec5b.sumSqForm.form Υ X 0 0 0 1 ≠ 0 := by
  obtain ⟨x₀, hx1, hx2, hpos⟩ := exists_pos_smoothWeight Υ
  have hx0_pos : 0 < x₀ := lt_of_lt_of_le zero_lt_one hx1
  refine ⟨2 / x₀, div_pos two_pos hx0_pos, ?_, ?_⟩
  · have hX_le : 2 / x₀ ≤ 2 := by rw [div_le_iff₀ hx0_pos]; linarith
    have hX_ge : 1 ≤ 2 / x₀ := by rw [le_div_iff₀ hx0_pos]; linarith
    set f : ℤ × ℤ → ℂ := fun xy =>
      ((Υ ((2 : ℝ) * (xy.1 : ℝ) / (2 / x₀)) * Υ ((2 : ℝ) * (xy.2 : ℝ) / (2 / x₀)) : ℝ) : ℂ)
    have heq : lambdaF Sec5b.sumSqForm.form Υ (2 / x₀) 0 0 0 2 = ∑ᶠ xy : ℤ × ℤ, f xy := by
      unfold lambdaF
      congr 1; ext xy
      simp [f, eChar]
    rw [heq]
    set S : Finset (ℤ × ℤ) := Finset.Icc (1 : ℤ) 2 ×ˢ Finset.Icc (1 : ℤ) 2
    have hsupp : Function.support f ⊆ (S : Set (ℤ × ℤ)) := by
      intro xy hxy
      rw [Function.mem_support] at hxy
      have h1 : Υ (2 * (xy.1 : ℝ) / (2 / x₀)) ≠ 0 := by
        intro h0; apply hxy; simp [f, h0]
      have h2 : Υ (2 * (xy.2 : ℝ) / (2 / x₀)) ≠ 0 := by
        intro h0; apply hxy; simp [f, h0]
      have hi1 : 2 * (xy.1 : ℝ) / (2 / x₀) ∈ Set.Icc (1 : ℝ) 2 := by
        by_contra hc; exact h1 (smoothWeight_eq_zero_of_not_mem Υ hc)
      have hi2 : 2 * (xy.2 : ℝ) / (2 / x₀) ∈ Set.Icc (1 : ℝ) 2 := by
        by_contra hc; exact h2 (smoothWeight_eq_zero_of_not_mem Υ hc)
      have hb1 : (1 : ℤ) ≤ xy.1 ∧ xy.1 ≤ 2 := by
        have hlo : (1 : ℝ) / 2 ≤ (xy.1 : ℝ) := by
          have := hi1.1; rw [le_div_iff₀ (div_pos two_pos hx0_pos)] at this; linarith
        have hhi : (xy.1 : ℝ) ≤ 2 := by
          have := hi1.2; rw [div_le_iff₀ (div_pos two_pos hx0_pos)] at this; linarith
        constructor <;> [exact_mod_cast (show (0 : ℤ) < xy.1 by
          exact_mod_cast (show (0 : ℝ) < (xy.1 : ℝ) by linarith)); exact_mod_cast hhi]
      have hb2 : (1 : ℤ) ≤ xy.2 ∧ xy.2 ≤ 2 := by
        have hlo : (1 : ℝ) / 2 ≤ (xy.2 : ℝ) := by
          have := hi2.1; rw [le_div_iff₀ (div_pos two_pos hx0_pos)] at this; linarith
        have hhi : (xy.2 : ℝ) ≤ 2 := by
          have := hi2.2; rw [div_le_iff₀ (div_pos two_pos hx0_pos)] at this; linarith
        constructor <;> [exact_mod_cast (show (0 : ℤ) < xy.2 by
          exact_mod_cast (show (0 : ℝ) < (xy.2 : ℝ) by linarith)); exact_mod_cast hhi]
      exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hb1, Finset.mem_Icc.mpr hb2⟩)
    rw [finsum_eq_sum_of_support_subset f hsupp]
    intro hzero
    have hre := congrArg Complex.re hzero
    simp only [Complex.re_sum, Complex.zero_re] at hre
    have hmem : ((1 : ℤ), (1 : ℤ)) ∈ S := by decide
    have hnonneg : ∀ xy ∈ S, 0 ≤ (f xy).re := fun xy _ => by
      simp only [f, Complex.ofReal_re]
      exact mul_nonneg (Υ.nonneg _) (Υ.nonneg _)
    have hle : (f (1, 1)).re ≤ ∑ xy ∈ S, (f xy).re :=
      Finset.single_le_sum hnonneg hmem
    have hval : (f (1, 1)).re = Υ x₀ * Υ x₀ := by
      simp only [f, Complex.ofReal_re, Int.cast_one, mul_one]
      have : (2 : ℝ) / (2 / x₀) = x₀ := by field_simp
      rw [this]
    have hpos' : 0 < (f (1, 1)).re := by rw [hval]; positivity
    linarith
  · have hX_le : 2 / x₀ ≤ 2 := by rw [div_le_iff₀ hx0_pos]; linarith
    have hX_ge : 1 ≤ 2 / x₀ := by rw [le_div_iff₀ hx0_pos]; linarith
    set g : ℤ × ℤ → ℂ := fun xy =>
      ((Υ (2 * (xy.1 : ℝ) / (2 / x₀)) * Υ ((xy.2 : ℝ) / (2 / x₀)) : ℝ) : ℂ)
    have heq : lambdaFOdd Sec5b.sumSqForm.form Υ (2 / x₀) 0 0 0 1 = ∑ᶠ xy : ℤ × ℤ, g xy := by
      unfold lambdaFOdd
      congr 1; ext xy
      simp [g, eChar]
    rw [heq]
    set S : Finset (ℤ × ℤ) := Finset.Icc (1 : ℤ) 2 ×ˢ Finset.Icc (1 : ℤ) 4
    have hsupp : Function.support g ⊆ (S : Set (ℤ × ℤ)) := by
      intro xy hxy
      rw [Function.mem_support] at hxy
      have h1 : Υ (2 * (xy.1 : ℝ) / (2 / x₀)) ≠ 0 := by
        intro h0; apply hxy; simp [g, h0]
      have h2 : Υ ((xy.2 : ℝ) / (2 / x₀)) ≠ 0 := by
        intro h0; apply hxy; simp [g, h0]
      have hi1 : 2 * (xy.1 : ℝ) / (2 / x₀) ∈ Set.Icc (1 : ℝ) 2 := by
        by_contra hc; exact h1 (smoothWeight_eq_zero_of_not_mem Υ hc)
      have hi2 : (xy.2 : ℝ) / (2 / x₀) ∈ Set.Icc (1 : ℝ) 2 := by
        by_contra hc; exact h2 (smoothWeight_eq_zero_of_not_mem Υ hc)
      have hb1 : (1 : ℤ) ≤ xy.1 ∧ xy.1 ≤ 2 := by
        have hlo : (1 : ℝ) / 2 ≤ (xy.1 : ℝ) := by
          have := hi1.1; rw [le_div_iff₀ (div_pos two_pos hx0_pos)] at this; linarith
        have hhi : (xy.1 : ℝ) ≤ 2 := by
          have := hi1.2; rw [div_le_iff₀ (div_pos two_pos hx0_pos)] at this; linarith
        constructor <;> [exact_mod_cast (show (0 : ℤ) < xy.1 by
          exact_mod_cast (show (0 : ℝ) < (xy.1 : ℝ) by linarith)); exact_mod_cast hhi]
      have hb2 : (1 : ℤ) ≤ xy.2 ∧ xy.2 ≤ 4 := by
        have hlo : (1 : ℝ) ≤ (xy.2 : ℝ) := by
          have := hi2.1; rw [le_div_iff₀ (div_pos two_pos hx0_pos)] at this; linarith
        have hhi : (xy.2 : ℝ) ≤ 4 := by
          have := hi2.2; rw [div_le_iff₀ (div_pos two_pos hx0_pos)] at this; linarith
        exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
      exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hb1, Finset.mem_Icc.mpr hb2⟩)
    rw [finsum_eq_sum_of_support_subset g hsupp]
    intro hzero
    have hre := congrArg Complex.re hzero
    simp only [Complex.re_sum, Complex.zero_re] at hre
    have hmem : ((1 : ℤ), (2 : ℤ)) ∈ S := by decide
    have hnonneg : ∀ xy ∈ S, 0 ≤ (g xy).re := fun xy _ => by
      simp only [g, Complex.ofReal_re]
      exact mul_nonneg (Υ.nonneg _) (Υ.nonneg _)
    have hle : (g (1, 2)).re ≤ ∑ xy ∈ S, (g xy).re :=
      Finset.single_le_sum hnonneg hmem
    have hval : (g (1, 2)).re = Υ x₀ * Υ x₀ := by
      simp only [g, Complex.ofReal_re, Int.cast_one, Int.cast_ofNat, mul_one]
      have : (2 : ℝ) / (2 / x₀) = x₀ := by field_simp
      rw [this]
    have hpos' : 0 < (g (1, 2)).re := by rw [hval]; positivity
    linarith

/-- Joint non-vacuity witness for §9: simultaneously activates the primitive positive null cone
condition on all four coordinate swaps of `fig1Root` (including `j = 0`), a `CircleParams` with
`P.C = 4`, a `SmoothWeight`, the concrete scale $N = 6^{125}$, $Q = X \in [X, M)$, valid distinct
pairs `(1, S1*S2)` and `(1, S2*S1)` in `familyPairs fig1Root P N` (inhabiting `offDiagPred`),
nonempty $u$- and $q$-summation ranges, a box cutoff `stdBoxCutoff P N Q ≥ 2`, both `0` and `-1`
in `symRes (q0Val ⌈Q⌉₊ 1)`, `0, 1, -1` in `Sec5b.symBox (stdBoxCutoff P N Q)`, and inhabitants of
`diagPred`, `offDiagPred`, `dualEqPred`, and `dualNePred` (both positive and negative frequencies)
simultaneously. -/
theorem joint_sec9_witness :
    ∃ (P : Sec3.CircleParams) (Υ : Sec3.SmoothWeight) (N : ℕ) (Q : ℝ) (p : Gamma × Gamma),
      (∀ j : Fin 4,
        descartesForm (Sec3.swapCoord j fig1Root) = 0 ∧
        IsPrimitiveQuadruple (Sec3.swapCoord j fig1Root) ∧
        0 < Sec3.swapCoord j fig1Root 0 + Sec3.swapCoord j fig1Root 1 +
            Sec3.swapCoord j fig1Root 2 + Sec3.swapCoord j fig1Root 3) ∧
      1 ≤ N ∧
      Sec3.paramX N ≤ Q ∧ Q < Sec3.paramM N ∧
      p ∈ Sec3.familyPairs fig1Root P N ∧
      (Sec5b.tag fig1Root p).IsValid ∧
      1 ∈ Finset.Ico 1 ⌈P.U N⌉₊ ∧
      ⌈Q⌉₊ ∈ Finset.Ico ⌈Q⌉₊ ⌈2 * Q⌉₊ ∧
      2 ≤ stdBoxCutoff P N Q ∧
      (0 : ℤ) ∈ symRes (q0Val ⌈Q⌉₊ 1) ∧
      (-1 : ℤ) ∈ symRes (q0Val ⌈Q⌉₊ 1) ∧
      (0 : ℤ) ∈ Sec5b.symBox (stdBoxCutoff P N Q) ∧
      (1 : ℤ) ∈ Sec5b.symBox (stdBoxCutoff P N Q) ∧
      (-1 : ℤ) ∈ Sec5b.symBox (stdBoxCutoff P N Q) ∧
      diagPred fig1Root 1 ⌈Q⌉₊ p p 0 0 0 0 ∧
      (∃ p' ∈ Sec3.familyPairs fig1Root P N, (Sec5b.tag fig1Root p').IsValid ∧
        offDiagPred fig1Root 1 ⌈Q⌉₊ p p' 0 0 0 0) ∧
      dualEqPred fig1Root 1 ⌈Q⌉₊ p p 0 0 0 0 ∧
      dualNePred fig1Root 1 ⌈Q⌉₊ p p 0 1 0 0 ∧
      dualNePred fig1Root 1 ⌈Q⌉₊ p p 0 (-1) 0 0 ∧
      0 ≤ IQEq fig1Root Υ P N Q ∧
      0 ≤ IQNe fig1Root Υ P N Q := by
  obtain ⟨P, hC⟩ := Sec3.exists_C_eq_four
  obtain ⟨Υ⟩ := Sec3.exists_smoothWeight
  obtain ⟨N, hN_eq⟩ : ∃ N : ℕ, N = 6 ^ 125 := ⟨6 ^ 125, rfl⟩
  have h1N_nat : 1 < N := by
    rw [hN_eq]
    exact one_lt_pow₀ (by norm_num : 1 < 6) (by norm_num : 125 ≠ 0)
  have h1N : (1 : ℝ) < (N : ℝ) := by exact_mod_cast h1N_nat
  have hNcast : (N : ℝ) = (6 : ℝ) ^ (125 : ℕ) := by
    rw [hN_eq, Nat.cast_pow, Nat.cast_ofNat]
  obtain ⟨Q, hQ_eq⟩ : ∃ Q : ℝ, Q = Sec3.paramX N := ⟨Sec3.paramX N, rfl⟩
  have hXpos : 0 < Q := by rw [hQ_eq]; unfold Sec3.paramX; positivity
  have hTgt1 : 1 < Sec3.paramT N := by
    unfold Sec3.paramT
    exact Real.one_lt_rpow h1N (by norm_num)
  have hQM : Q < Sec3.paramM N := by
    unfold Sec3.paramM
    rw [← hQ_eq]
    nlinarith
  have hp : ((1 : Gamma), Sec5b.fig1S1S2) ∈ Sec3.familyPairs fig1Root P N := by
    rw [hNcast]
    exact Sec3.one_fig1S1S2_mem_familyPairs P hC
  have hp' : ((1 : Gamma), fig1S2S1) ∈ Sec3.familyPairs fig1Root P N := by
    rw [hNcast]
    exact one_fig1S2S1_mem_familyPairs P hC
  have hvalid : (Sec5b.tag fig1Root ((1 : Gamma), Sec5b.fig1S1S2)).IsValid := by
    simpa [Sec5b.tag] using Sec5b.fig1_S1S2_isValid
  have hvalid' : (Sec5b.tag fig1Root ((1 : Gamma), fig1S2S1)).IsValid := by
    simpa [Sec5b.tag] using fig1_S2S1_isValid
  have hoff : offDiagPred fig1Root 1 ⌈Q⌉₊ ((1 : Gamma), Sec5b.fig1S1S2) ((1 : Gamma), fig1S2S1)
      0 0 0 0 := by
    simp only [offDiagPred, Sec5b.tag, one_mul, Sec5b.fig1_S1S2_ofGamma_eq, fig1_S2S1_ofGamma_eq]
    decide
  have hQ0_gt1 : 1 < P.Q₀ N := by
    unfold Sec3.CircleParams.Q₀
    exact Real.one_lt_rpow hTgt1 (div_pos (sub_pos.mpr P.Θ₁_lt_delta) (by norm_num))
  have hU_gt1 : 1 < P.U N := by
    unfold Sec3.CircleParams.U
    exact Real.one_lt_rpow hQ0_gt1 (div_pos (sq_pos_of_pos P.η₀_pos) (by norm_num))
  have hu1 : 1 ∈ Finset.Ico 1 ⌈P.U N⌉₊ := by
    rw [Finset.mem_Ico]
    exact ⟨le_rfl, Nat.lt_ceil.mpr (by exact_mod_cast hU_gt1)⟩
  have hQ_gt1 : 1 < Q := by
    rw [hQ_eq]
    unfold Sec3.paramX
    exact Real.one_lt_rpow h1N (by norm_num)
  have hqmem : ⌈Q⌉₊ ∈ Finset.Ico ⌈Q⌉₊ ⌈2 * Q⌉₊ := by
    rw [Finset.mem_Ico]
    refine ⟨le_rfl, Nat.lt_ceil.mpr ?_⟩
    have hceil_lt : (⌈Q⌉₊ : ℝ) < Q + 1 := Nat.ceil_lt_add_one (le_of_lt hXpos)
    linarith
  have hL2 : 2 ≤ stdBoxCutoff P N Q := by
    unfold stdBoxCutoff boxCutoff
    have hNpow : 1 < (N : ℝ) ^ ((1 : ℝ) / 100000) := Real.one_lt_rpow h1N (by norm_num)
    have hgt1 : (1 : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 100000) * P.U N * Q / Sec3.paramX N := by
      rw [← hQ_eq, mul_div_cancel_right₀ _ (ne_of_gt hXpos)]
      nlinarith
    have hlt : 1 < ⌈(N : ℝ) ^ ((1 : ℝ) / 100000) * P.U N * Q / Sec3.paramX N⌉₊ :=
      Nat.lt_ceil.mpr (by exact_mod_cast hgt1)
    omega
  have hq_ge2 : 2 ≤ ⌈Q⌉₊ := by
    have hlt : 1 < ⌈Q⌉₊ := Nat.lt_ceil.mpr (by exact_mod_cast hQ_gt1)
    omega
  have hq0_eq : q0Val ⌈Q⌉₊ 1 = ⌈Q⌉₊ := by
    unfold q0Val qTilde
    simp
  have h0sym : (0 : ℤ) ∈ symRes (q0Val ⌈Q⌉₊ 1) := by
    unfold symRes
    rw [hq0_eq, Finset.mem_Ico]
    omega
  have hm1sym : (-1 : ℤ) ∈ symRes (q0Val ⌈Q⌉₊ 1) := by
    unfold symRes
    rw [hq0_eq, Finset.mem_Ico]
    omega
  have h0box : (0 : ℤ) ∈ Sec5b.symBox (stdBoxCutoff P N Q) := by
    rw [Sec5b.mem_symBox_iff]
    omega
  have h1box : (1 : ℤ) ∈ Sec5b.symBox (stdBoxCutoff P N Q) := by
    rw [Sec5b.mem_symBox_iff]
    omega
  have hm1box : (-1 : ℤ) ∈ Sec5b.symBox (stdBoxCutoff P N Q) := by
    rw [Sec5b.mem_symBox_iff]
    omega
  have hdualNe_pos : dualNePred fig1Root 1 ⌈Q⌉₊ ((1 : Gamma), Sec5b.fig1S1S2)
      ((1 : Gamma), Sec5b.fig1S1S2) 0 1 0 0 := by
    refine ⟨rfl, ?_⟩
    have hposDef := hvalid.isPosDef
    have heff_ne : effM 1 (q0Val ⌈Q⌉₊ 1) 1 ≠ 0 := by
      unfold effM
      split_ifs <;> norm_num
    have hpos_eval := hposDef.eval_pos (y := (-0 : ℤ)) (Or.inl heff_ne)
    have hzero_eval : (Sec5b.tag fig1Root ((1 : Gamma), Sec5b.fig1S1S2)).form.eval
        (effM 1 (q0Val ⌈Q⌉₊ 1) 0) (-0) = 0 := by
      unfold effM Sec5b.BinaryQuadForm.eval
      split_ifs <;> ring
    omega
  have hdualNe_neg : dualNePred fig1Root 1 ⌈Q⌉₊ ((1 : Gamma), Sec5b.fig1S1S2)
      ((1 : Gamma), Sec5b.fig1S1S2) 0 (-1) 0 0 := by
    refine ⟨rfl, ?_⟩
    have hposDef := hvalid.isPosDef
    have heff_ne : effM 1 (q0Val ⌈Q⌉₊ 1) (-1) ≠ 0 := by
      unfold effM
      split_ifs <;> norm_num
    have hpos_eval := hposDef.eval_pos (y := (-0 : ℤ)) (Or.inl heff_ne)
    have hzero_eval : (Sec5b.tag fig1Root ((1 : Gamma), Sec5b.fig1S1S2)).form.eval
        (effM 1 (q0Val ⌈Q⌉₊ 1) 0) (-0) = 0 := by
      unfold effM Sec5b.BinaryQuadForm.eval
      split_ifs <;> ring
    omega
  have hU_nonneg : 0 ≤ P.U N := le_of_lt (lt_trans zero_lt_one hU_gt1)
  have hIQEq_nonneg : 0 ≤ IQEq fig1Root Υ P N Q :=
    mul_nonneg hU_nonneg (norm_nonneg _)
  have hIQNe_nonneg : 0 ≤ IQNe fig1Root Υ P N Q :=
    mul_nonneg hU_nonneg (norm_nonneg _)
  refine ⟨P, Υ, N, Q, ((1 : Gamma), Sec5b.fig1S1S2),
    fun j => isPosPrimNull_swapCoord fig1Root fig1Root_isPrimitiveRootQuadruple j,
    le_of_lt h1N_nat, le_of_eq hQ_eq.symm, hQM, hp, hvalid, hu1, hqmem, hL2, h0sym, hm1sym,
    h0box, h1box, hm1box, rfl, ⟨((1 : Gamma), fig1S2S1), hp', hvalid', hoff⟩, ⟨rfl, rfl⟩,
    hdualNe_pos, hdualNe_neg, hIQEq_nonneg, hIQNe_nonneg⟩

/-- Same-scale active-term witness for §9 analytic definitions: at scale $N = 6^{125}$,
`P.C = 4`, with prime $q \in (X, 2\lceil X\rceil] \subset [X, M)$, a normalized smooth bump
`Υ` supported on $[1, 2]$, and off-diagonal Fig. 1 family pairs `(1, S1*S2)` and `(1, S2*S1)`,
all six core analytic quantities `Rfu_hat`, `lambdaEff`, `SfEff`, `(archIntegral ...).re`,
`SsumEff`, and `lemma9_1RHS ... (offDiagPred fig1Root)` are simultaneously active (nonzero /
strictly positive) at the same scale and parameters. -/
theorem active_terms :
    ∃ (P : Sec3.CircleParams) (Υ : Sec3.SmoothWeight) (N q : ℕ) (p p' : Gamma × Gamma),
      1 ≤ N ∧ 1 ≤ q ∧ Sec3.paramX N ≤ q ∧ (q : ℝ) < Sec3.paramM N ∧
      1 < P.U N ∧ p ∈ Sec3.familyPairs fig1Root P N ∧
      p' ∈ Sec3.familyPairs fig1Root P N ∧ offDiagPred fig1Root 1 q p p' 0 0 0 0 ∧
      (0 : ℤ) ∈ symRes (q0Val q 1) ∧
      let F := Sec5b.tag fig1Root p
      let G := Sec5b.tag fig1Root p'
      let X := Sec3.paramX N
      Rfu_hat F.form Υ X 1 0 ≠ 0 ∧ lambdaEff F.form Υ X 0 q 1 0 0 ≠ 0 ∧
      SfEff F.form q 1 1 0 0 ≠ 0 ∧ 0 < (archIntegral Υ N q 1 F F 0 0 0 0).re ∧
      SsumEff q 1 F G 0 0 0 0 ≠ 0 ∧
      0 < lemma9_1RHS fig1Root P N q (stdBoxCutoff P N q) (offDiagPred fig1Root) := by
  obtain ⟨P, hC⟩ := Sec3.exists_C_eq_four
  let bump : ContDiffBump (3 / 2 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let Υ : Sec3.SmoothWeight :=
    ⟨bump.normed MeasureTheory.volume, bump.contDiff_normed, bump.nonneg_normed, by
      rw [bump.tsupport_normed_eq, Real.closedBall_eq_Icc]
      norm_num [bump], bump.integral_normed⟩
  obtain ⟨N, hN_eq⟩ : ∃ N : ℕ, N = 6 ^ 125 := ⟨6 ^ 125, rfl⟩
  have h1N_nat : 1 < N := by
    rw [hN_eq]
    exact one_lt_pow₀ (by norm_num : 1 < 6) (by norm_num : 125 ≠ 0)
  have h1N : (1 : ℝ) < (N : ℝ) := by exact_mod_cast h1N_nat
  have hNcast : (N : ℝ) = (6 : ℝ) ^ (125 : ℕ) := by
    rw [hN_eq, Nat.cast_pow, Nat.cast_ofNat]
  set X : ℝ := Sec3.paramX N
  have hX_gt_1000 : (1000 : ℝ) < X := by
    have hpow : (6 : ℝ) ^ (10 : ℝ) < (6 : ℝ) ^ ((125 : ℝ) * (99 / 200 : ℝ)) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
    have hX_eq : X = (6 : ℝ) ^ ((125 : ℝ) * (99 / 200 : ℝ)) := by
      simp only [X, Sec3.paramX, hNcast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 6)]
      norm_num
    have h610 : (1000 : ℝ) < (6 : ℝ) ^ (10 : ℝ) := by
      rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    linarith
  have hXpos : 0 < X := by linarith
  have hT_gt_6 : (6 : ℝ) < Sec3.paramT N := by
    have hTeq : Sec3.paramT N = (6 : ℝ) ^ ((125 : ℝ) * (1 / 100 : ℝ)) := by
      simp only [Sec3.paramT, hNcast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 6)]
      norm_num
    have h1 : (6 : ℝ) ^ (1 : ℝ) < (6 : ℝ) ^ ((125 : ℝ) * (1 / 100 : ℝ)) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
    simpa [hTeq] using h1
  have hTgt1 : 1 < Sec3.paramT N := by linarith
  have hQ0_gt1 : 1 < P.Q₀ N := by
    unfold Sec3.CircleParams.Q₀
    exact Real.one_lt_rpow hTgt1 (div_pos (sub_pos.mpr P.Θ₁_lt_delta) (by norm_num))
  have hU_gt1 : 1 < P.U N := by
    unfold Sec3.CircleParams.U
    exact Real.one_lt_rpow hQ0_gt1 (div_pos (sq_pos_of_pos P.η₀_pos) (by norm_num))
  have hceil_ne : ⌈X⌉₊ ≠ 0 := (Nat.ceil_pos.mpr hXpos).ne'
  obtain ⟨q, hqp, hq_gt_ceil, hq_le_two_ceil⟩ := Nat.exists_prime_lt_and_le_two_mul ⌈X⌉₊ hceil_ne
  have : Fact q.Prime := ⟨hqp⟩
  have hq1 : 1 ≤ q := hqp.one_le
  have hX_le_q : X ≤ (q : ℝ) := by
    have h1 : X ≤ (⌈X⌉₊ : ℝ) := Nat.le_ceil X
    have h2 : (⌈X⌉₊ : ℝ) < (q : ℝ) := by exact_mod_cast hq_gt_ceil
    linarith
  have hq_gt_1000 : 1000 < q := by
    have h1 : (1000 : ℝ) < (q : ℝ) := lt_of_lt_of_le hX_gt_1000 hX_le_q
    exact_mod_cast h1
  have hq2 : q ≠ 2 := by omega
  have hq_odd : Odd q := hqp.odd_of_ne_two hq2
  have hq_lt_M : (q : ℝ) < Sec3.paramM N := by
    have hq_le : (q : ℝ) ≤ 2 * (⌈X⌉₊ : ℝ) := by exact_mod_cast hq_le_two_ceil
    have hceil_lt : (⌈X⌉₊ : ℝ) < X + 1 := Nat.ceil_lt_add_one (le_of_lt hXpos)
    unfold Sec3.paramM
    nlinarith
  let p : Gamma × Gamma := ((1 : Gamma), Sec5b.fig1S1S2)
  let p' : Gamma × Gamma := ((1 : Gamma), fig1S2S1)
  have hp : p ∈ Sec3.familyPairs fig1Root P N := by
    rw [hNcast]
    exact Sec3.one_fig1S1S2_mem_familyPairs P hC
  have hp' : p' ∈ Sec3.familyPairs fig1Root P N := by
    rw [hNcast]
    exact one_fig1S2S1_mem_familyPairs P hC
  have hF_eq : Sec5b.tag fig1Root p = ⟨⟨298, 151, 265⟩, 237⟩ := by
    simpa [p, Sec5b.tag] using Sec5b.fig1_S1S2_ofGamma_eq
  have hG_eq : Sec5b.tag fig1Root p' = ⟨⟨554, 279, 185⟩, 157⟩ := by
    simpa [p', Sec5b.tag] using fig1_S2S1_ofGamma_eq
  have hF_valid : (Sec5b.tag fig1Root p).IsValid := by
    simpa [p, Sec5b.tag] using Sec5b.fig1_S1S2_isValid
  have hG_valid : (Sec5b.tag fig1Root p').IsValid := by
    simpa [p', Sec5b.tag] using fig1_S2S1_isValid
  have hoff : offDiagPred fig1Root 1 q p p' 0 0 0 0 := by
    simp only [offDiagPred, hF_eq, hG_eq]
    decide
  have hq0_eq : q0Val q 1 = q := by
    unfold q0Val qTilde
    simp
  have hu0_eq : u0Val q 1 = 1 := by
    unfold u0Val qTilde
    simp
  have h0sym : (0 : ℤ) ∈ symRes (q0Val q 1) := by
    unfold symRes
    rw [hq0_eq, Finset.mem_Ico]
    omega
  -- Positivity of Υ on (1, 2) and activation of Rfu_hat and lambdaEff at zero frequency
  have hΥ_pos_Ioo : ∀ x : ℝ, 1 < x → x < 2 → 0 < Υ x := by
    intro x hx1 hx2
    have hmem : x ∈ Metric.ball (3 / 2 : ℝ) (1 / 2) := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith
    have hne : Υ x ≠ 0 := by
      have hsupp : Function.support (bump.normed MeasureTheory.volume) =
          Metric.ball (3 / 2 : ℝ) (1 / 2) := by
        simpa [bump] using bump.support_normed_eq (μ := MeasureTheory.volume)
      have : x ∈ Function.support (bump.normed MeasureTheory.volume) := hsupp.symm ▸ hmem
      simpa [Υ, Function.mem_support] using this
    exact lt_of_le_of_ne (Υ.nonneg x) hne.symm
  have hlambdaEff_eq : ∀ β : ℝ,
      lambdaEff (Sec5b.tag fig1Root p).form Υ X β q 1 0 0 =
        lambdaFOdd (Sec5b.tag fig1Root p).form Υ X β 0 0 1 := by
    intro β
    have hodd1 : Odd (1 : ℕ) := ⟨0, rfl⟩
    simp only [lambdaEff, hq0_eq, hodd1, hq_odd, and_self, ↓reduceIte, Int.cast_zero, zero_div]
  have hRfu_eq_lambda :
      Rfu_hat (Sec5b.tag fig1Root p).form Υ X 1 0 =
        lambdaFOdd (Sec5b.tag fig1Root p).form Υ X 0 0 0 1 := by
    unfold Rfu_hat lambdaFOdd
    congr 1; ext xy
    simp [eChar]
  have hlambda0_pos : 0 < (lambdaFOdd (Sec5b.tag fig1Root p).form Υ X 0 0 0 1).re := by
    rw [lambdaFOdd_one_eq_sum _ Υ hXpos 0]
    simp only [zero_mul, eChar, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
      Complex.re_sum, Complex.ofReal_re]
    set k : ℤ := ⌈(3 / 4 : ℝ) * X⌉
    have hk_ge : (3 / 4 : ℝ) * X ≤ (k : ℝ) := Int.le_ceil _
    have hk_lt : (k : ℝ) < (3 / 4 : ℝ) * X + 1 := Int.ceil_lt_add_one _
    have hk_mem : (k, 2 * k) ∈ Finset.Icc (0 : ℤ) ⌈X⌉ ×ˢ Finset.Icc (0 : ℤ) ⌈2 * X⌉ := by
      rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · exact_mod_cast (show (0 : ℝ) ≤ (k : ℝ) by linarith)
      · exact Int.le_ceil_iff.mpr (by linarith)
      · exact_mod_cast (show (0 : ℝ) ≤ ((2 * k : ℤ) : ℝ) by push_cast; linarith)
      · exact Int.le_ceil_iff.mpr (by push_cast; linarith)
    have hnonneg : ∀ xy ∈ Finset.Icc (0 : ℤ) ⌈X⌉ ×ˢ Finset.Icc (0 : ℤ) ⌈2 * X⌉,
        0 ≤ Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) := fun xy _ =>
      mul_nonneg (Υ.nonneg _) (Υ.nonneg _)
    have hsingle := Finset.single_le_sum hnonneg hk_mem
    have harg1 : 1 < 2 * (k : ℝ) / X := by rw [lt_div_iff₀ hXpos]; linarith
    have harg2 : 2 * (k : ℝ) / X < 2 := by rw [div_lt_iff₀ hXpos]; linarith
    have hterm_pos : 0 < Υ (2 * (k : ℝ) / X) * Υ (((2 * k : ℤ) : ℝ) / X) := by
      have hcast : ((2 * k : ℤ) : ℝ) / X = 2 * (k : ℝ) / X := by push_cast; ring
      rw [hcast]
      exact mul_pos (hΥ_pos_Ioo _ harg1 harg2) (hΥ_pos_Ioo _ harg1 harg2)
    linarith
  have hlambda0_ne : lambdaFOdd (Sec5b.tag fig1Root p).form Υ X 0 0 0 1 ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_re] at hlambda0_pos
    exact lt_irrefl 0 hlambda0_pos
  have hRfu_ne : Rfu_hat (Sec5b.tag fig1Root p).form Υ X 1 0 ≠ 0 := by
    rw [hRfu_eq_lambda]
    exact hlambda0_ne
  have hlambdaEff_ne : lambdaEff (Sec5b.tag fig1Root p).form Υ X 0 q 1 0 0 ≠ 0 := by
    rw [hlambdaEff_eq 0]
    exact hlambda0_ne
  -- Strict positivity of diagonal archIntegral by continuity at β = 0
  have harch_pos : 0 < (archIntegral Υ N q 1 (Sec5b.tag fig1Root p) (Sec5b.tag fig1Root p) 0 0 0 0).re := by
    unfold archIntegral
    set R : ℝ := 1 / ((q : ℝ) * Sec3.paramM N)
    have hMpos : 0 < Sec3.paramM N := by unfold Sec3.paramM; positivity
    have hRpos : 0 < R := by positivity
    have hset : {β : ℝ | |β| < R} = Set.Ioo (-R) R := by
      ext β; simp [Set.mem_Ioo, abs_lt]
    rw [hset]
    set g : ℝ → ℝ := fun β => ‖lambdaFOdd (Sec5b.tag fig1Root p).form Υ X β 0 0 1‖ ^ 2
    have hint_eq :
        ∫ β in Set.Ioo (-R) R,
          lambdaEff (Sec5b.tag fig1Root p).form Υ (Sec3.paramX N) β q 1 0 0 *
            starRingEnd ℂ (lambdaEff (Sec5b.tag fig1Root p).form Υ (Sec3.paramX N) β q 1 0 0) *
            eChar (β * (((Sec5b.tag fig1Root p).shift - (Sec5b.tag fig1Root p).shift : ℤ) : ℝ)) =
        ((∫ β in Set.Ioo (-R) R, g β : ℝ) : ℂ) := by
      have hofR : ∫ β in Set.Ioo (-R) R, ((g β : ℝ) : ℂ) =
          ((∫ β in Set.Ioo (-R) R, g β : ℝ) : ℂ) := by
        simpa [RCLike.ofReal_eq_complex_ofReal] using
          (integral_ofReal (𝕜 := ℂ) (f := g) (μ := MeasureTheory.volume.restrict (Set.Ioo (-R) R)))
      rw [← hofR]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun β _ => ?_
      change lambdaEff (Sec5b.tag fig1Root p).form Υ X β q 1 0 0 *
          starRingEnd ℂ (lambdaEff (Sec5b.tag fig1Root p).form Υ X β q 1 0 0) *
          eChar (β * (((Sec5b.tag fig1Root p).shift - (Sec5b.tag fig1Root p).shift : ℤ) : ℝ)) =
        ((g β : ℝ) : ℂ)
      rw [sub_self, Int.cast_zero, mul_zero, hlambdaEff_eq β]
      have he0 : eChar 0 = 1 := by simp [eChar]
      rw [he0, mul_one, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hint_eq, Complex.ofReal_re]
    have hg_cont : Continuous g :=
      (continuous_norm.comp (continuous_lambdaFOdd_one _ Υ hXpos)).pow 2
    have hg_int : MeasureTheory.IntegrableOn g (Set.Ioo (-R) R) MeasureTheory.volume :=
      (hg_cont.continuousOn.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
    have hg_nonneg : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioo (-R) R)] g :=
      Filter.Eventually.of_forall fun β => sq_nonneg _
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae hg_nonneg hg_int]
    have hopen : IsOpen (Function.support g ∩ Set.Ioo (-R) R) :=
      (hg_cont.isOpen_support).inter isOpen_Ioo
    have h0mem : (0 : ℝ) ∈ Function.support g ∩ Set.Ioo (-R) R := by
      refine ⟨?_, by constructor <;> linarith⟩
      rw [Function.mem_support]
      exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hlambda0_ne)
    exact hopen.measure_pos MeasureTheory.volume ⟨0, h0mem⟩
  -- Nonvanishing of SfEff and SsumEff via odd-prime quadratic Gauss sum
  have hFA : ((Sec5b.tag fig1Root p).form.A : ZMod q) ≠ 0 := by
    rw [hF_eq]
    exact_mod_cast zmod_natCast_ne_zero_of_lt_prime (q := q) (k := 298) (by norm_num) (by omega)
  have hFa : ((Sec5b.tag fig1Root p).shift : ZMod q) ≠ 0 := by
    rw [hF_eq]
    exact_mod_cast zmod_natCast_ne_zero_of_lt_prime (q := q) (k := 237) (by norm_num) (by omega)
  have hGA : ((Sec5b.tag fig1Root p').form.A : ZMod q) ≠ 0 := by
    rw [hG_eq]
    exact_mod_cast zmod_natCast_ne_zero_of_lt_prime (q := q) (k := 554) (by norm_num) (by omega)
  have hGa : ((Sec5b.tag fig1Root p').shift : ZMod q) ≠ 0 := by
    rw [hG_eq]
    exact_mod_cast zmod_natCast_ne_zero_of_lt_prime (q := q) (k := 157) (by norm_num) (by omega)
  have hdiff : (((Sec5b.tag fig1Root p').shift - (Sec5b.tag fig1Root p).shift : ℤ) : ZMod q) ≠ 0 := by
    rw [hF_eq, hG_eq]
    have h80 : ((80 : ℕ) : ZMod q) ≠ 0 :=
      zmod_natCast_ne_zero_of_lt_prime (q := q) (k := 80) (by norm_num) (by omega)
    have hneg : (((157 - 237 : ℤ) : ZMod q)) = -((80 : ℕ) : ZMod q) := by
      norm_num
    simpa [hneg] using neg_ne_zero.mpr h80
  have h4ne : (((1 : ℤ) * (4 * (1 : ℤ)) : ℤ) : ZMod q) ≠ 0 := by
    simpa using zmod_natCast_ne_zero_of_lt_prime (q := q) (k := 4) (by norm_num) (by omega)
  have hSf_ne : SfEff (Sec5b.tag fig1Root p).form q 1 1 0 0 ≠ 0 := by
    have hnotEven1 : ¬ Even (1 : ℕ) := by decide
    simp only [SfEff, hnotEven1, hq0_eq, hq_odd, hu0_eq, ↓reduceIte, Nat.cast_one, mul_zero]
    rw [Sf_prime_zero_zero (Sec5b.tag fig1Root p).form hq2 (Sec5b.tag fig1Root p).shift
      hF_valid.2.2.2 _ h4ne hFA hFa]
    have hchi_ne : ((quadraticChar (ZMod q) (-1) : ℤ) : ℂ) ≠ 0 := by
      have h1 : quadraticChar (ZMod q) (-1) ≠ 0 :=
        (quadraticChar_eq_zero_iff).not.mpr (neg_ne_zero.mpr one_ne_zero)
      exact_mod_cast h1
    exact div_ne_zero hchi_ne (Nat.cast_ne_zero.mpr hqp.ne_zero)
  have hSsum_eq :
      SsumEff q 1 (Sec5b.tag fig1Root p) (Sec5b.tag fig1Root p') 0 0 0 0 = -(1 : ℂ) / (q : ℂ) ^ 2 :=
    SsumEff_prime_one_zero hq2 _ _ hF_valid hG_valid hFA hFa hGA hGa hdiff
  have hSsum_ne : SsumEff q 1 (Sec5b.tag fig1Root p) (Sec5b.tag fig1Root p') 0 0 0 0 ≠ 0 := by
    rw [hSsum_eq]
    exact div_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hqp.ne_zero))
  -- Positivity of lemma9_1RHS at Q = q via the active term (u=1, q'=q, n=m=n'=m'=0, p, p')
  have hrhs_pos : 0 < lemma9_1RHS fig1Root P N q (stdBoxCutoff P N q) (offDiagPred fig1Root) := by
    have hpref_pos : 0 < P.U N * Sec3.paramX N ^ 3 / ((q : ℝ) * Sec3.paramT N) := by
      have hqposR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqp.pos
      have hTpos : 0 < Sec3.paramT N := by linarith
      have hUpos : 0 < P.U N := by linarith
      positivity
    have hu1_mem : 1 ∈ Finset.Ico 1 ⌈P.U N⌉₊ := by
      rw [Finset.mem_Ico]
      exact ⟨le_rfl, Nat.lt_ceil.mpr (by exact_mod_cast hU_gt1)⟩
    have hq_mem : q ∈ Finset.Ico ⌈(q : ℝ)⌉₊ ⌈2 * (q : ℝ)⌉₊ := by
      rw [Finset.mem_Ico, Nat.ceil_natCast,
        show 2 * (q : ℝ) = ((2 * q : ℕ) : ℝ) by push_cast; ring, Nat.ceil_natCast]
      omega
    have h0box : (0 : ℤ) ∈ Sec5b.symBox (stdBoxCutoff P N q) := by
      have hLpos : 0 < stdBoxCutoff P N q := by
        unfold stdBoxCutoff boxCutoff
        exact Nat.ceil_pos.mpr (by
          have hqposR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqp.pos
          have hUpos : 0 < P.U N := by linarith
          positivity)
      rw [Sec5b.mem_symBox_iff]
      omega
    exact lemma9_1RHS_pos_of_term fig1Root P N q (stdBoxCutoff P N q) (offDiagPred fig1Root)
      hpref_pos hu1_mem hq_mem h0box h0box h0box h0box hp hp' hoff hSsum_ne
  exact ⟨P, Υ, N, q, p, p', le_of_lt h1N_nat, hq1, hX_le_q, hq_lt_M, hU_gt1, hp, hp', hoff,
    h0sym, hRfu_ne, hlambdaEff_ne, hSf_ne, harch_pos, hSsum_ne, hrhs_pos⟩

end Apollonian.Sec9
