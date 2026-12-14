module

public import Apollonian.Sec9a
import Apollonian.Sec9_Imports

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
