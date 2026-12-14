module

public import Apollonian.Sec2c
import Apollonian.Sec2_Imports

/-!
# Section 2: claims false as printed

Leaf file (nothing imports it). Each `Printed.<name>` is the exact printed claim, next to
`Printed.<name>_false : ¬ Printed.<name>`. Evidence is recorded in the docstrings and in
`.agent/REPORT.md`.
-/

public section

namespace Apollonian.Sec2

open Matrix

/-- Paper: §2.2, eq. (2.6), p. 7. "Recall the spin homomorphism $\rho : \mathrm{SL}_2 \to
\mathrm{SO}(2,1)$, embedded for our purposes in $\mathrm{SL}_4$, given explicitly by (2.6)."
Printed claim: the explicit map (2.6) is multiplicative on $\mathrm{SL}_2(\mathbb{R})$. -/
def Printed.spinRho_isHom : Prop :=
  ∀ g h : SpecialLinearGroup (Fin 2) ℝ, spinRho (g * h) = spinRho g * spinRho h

/-- The printed formula (2.6) is an anti-homomorphism, not a homomorphism.
Counterexample: $g = T_1 = \begin{pmatrix} 1 & 2 \\ 0 & 1 \end{pmatrix}$,
$h = T_2 = \begin{pmatrix} 1 & 0 \\ 2 & 1 \end{pmatrix}$; the $(1,1)$ entry (0-indexed) of
$\rho(T_1 T_2)$ is $5^2 = 25$, while that of $\rho(T_1)\rho(T_2)$ is $1$. -/
theorem Printed.spinRho_isHom_false : ¬ Printed.spinRho_isHom := by
  intro H
  set g : SpecialLinearGroup (Fin 2) ℝ := ⟨!![1, 2; 0, 1], by simp [Matrix.det_fin_two_of]⟩ with hg
  set k : SpecialLinearGroup (Fin 2) ℝ := ⟨!![1, 0; 2, 1], by simp [Matrix.det_fin_two_of]⟩ with hk
  have h := congrFun (congrFun (H g k) 1) 1
  have e : ((g * k : SpecialLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![5, 2; 2, 1] := by
    rw [SpecialLinearGroup.coe_mul, hg, hk]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  simp only [spinRho] at h
  rw [e] at h
  simp [hg, hk, Matrix.mul_apply, Fin.sum_univ_four] at h
  norm_num at h

/-- Paper: §2.3, p. 10. "Then there is a homomorphism $\iota_0 : \mathrm{SL}(2, \mathbb{C}) \to
\mathrm{SO}_{\tilde F}(\mathbb{R})$, sending $g$ to [the printed matrix]."
Printed claim: the printed map is multiplicative. -/
def Printed.iota0_isHom : Prop :=
  ∀ g h : SpecialLinearGroup (Fin 2) ℂ, iota0 (g * h) = iota0 g * iota0 h

/-- The printed formula for $\iota_0$ is an anti-homomorphism, not a homomorphism.
Counterexample: $g = g_1 = \begin{pmatrix} 1 & 4i \\ 0 & 1 \end{pmatrix}$,
$h = g_2 = \begin{pmatrix} -2 & i \\ i & 0 \end{pmatrix}$ (generators of Lemma 2.2):
$g_1 g_2 = \begin{pmatrix} -6 & i \\ i & 0 \end{pmatrix}$, so the $(0,0)$ entry of
$\iota_0(g_1 g_2)$ is $36$, while that of $\iota_0(g_1)\iota_0(g_2)$ is $4$. -/
theorem Printed.iota0_isHom_false : ¬ Printed.iota0_isHom := by
  intro H
  have h := congrFun (congrFun (H gTilde1 gTilde2) 0) 0
  have e : ((gTilde1 * gTilde2 : SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      !![-6, Complex.I; Complex.I, 0] := by
    rw [SpecialLinearGroup.coe_mul]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [gTilde1, gTilde2, Matrix.mul_apply, Fin.sum_univ_two]
    ring_nf
    simp [Complex.I_sq]
    norm_num
  simp only [iota0] at h
  rw [e] at h
  simp [iota0Formula, gTilde1, gTilde2, Matrix.mul_apply, Fin.sum_univ_four] at h

/-- Paper: Lemma 2.3 (2), eq. (2.19), p. 11 ([22]). "If $(q, 6) = 1$ then
$\Gamma/\Gamma(q) \cong \mathrm{SO}_F(\mathbb{Z}/q\mathbb{Z})$."
($\mathrm{SO}_F(\mathbb{Z}/q\mathbb{Z})$ = `SOFMod (ZMod q)`; for odd $q$ this agrees with the
functional definition $F(gv) = F(v)$.) -/
def Printed.lemma_2_3_2 : Prop :=
  ∀ q : ℕ, Nat.Coprime q 6 → Nonempty ((Gamma ⧸ GammaCong q) ≃* SOFMod (ZMod q))

/-- Paper: Lemma 2.3 (3), p. 11 ([22]), `2`-power half (Gram-matrix model `SOFMod`).
"If $q = 2^\ell$, $\ell \ge 3$, then $\Gamma/\Gamma(q)$ is the full preimage of $\Gamma/\Gamma(8)$
under the projection $\mathrm{SO}_F(\mathbb{Z}/q\mathbb{Z}) \to \mathrm{SO}_F(\mathbb{Z}/8\mathbb{Z})$."
Here $\mathrm{SO}_F(\mathbb{Z}/2^\ell\mathbb{Z})$ is modeled by Gram preservation (`SOFMod`).
See `Printed.lemma_2_3_3_two_form` for the pointwise form-preservation reading. -/
def Printed.lemma_2_3_3_two : Prop :=
  ∀ (ℓ : ℕ) (hℓ : 3 ≤ ℓ) (g : GL (Fin 4) (ZMod (2 ^ ℓ))),
    g ∈ (reduceMod (2 ^ ℓ)).range ↔
      g ∈ SOFMod (ZMod (2 ^ ℓ)) ∧
        Matrix.GeneralLinearGroup.map (ZMod.castHom (pow_dvd_pow 2 hℓ) (ZMod (2 ^ 3))) g ∈
          (reduceMod (2 ^ 3)).range

/-- Paper: Lemma 2.3 (3), p. 11 ([22]), `2`-power half (pointwise form-preservation model).
Same claim as `Printed.lemma_2_3_3_two`, replacing Gram preservation `g ∈ SOFMod` by
determinant 1 and pointwise preservation $F(gv) = F(v)$ over $\mathbb{Z}/2^\ell\mathbb{Z}$. -/
def Printed.lemma_2_3_3_two_form : Prop :=
  ∀ (ℓ : ℕ) (hℓ : 3 ≤ ℓ) (g : GL (Fin 4) (ZMod (2 ^ ℓ))),
    g ∈ (reduceMod (2 ^ ℓ)).range ↔
      (g.val.det = 1 ∧
        (∀ v : Fin 4 → ZMod (2 ^ ℓ),
          let w := g.val.mulVec v
          w ⬝ᵥ (descartesGram _).mulVec w = v ⬝ᵥ (descartesGram _).mulVec v)) ∧
        Matrix.GeneralLinearGroup.map (ZMod.castHom (pow_dvd_pow 2 hℓ) (ZMod (2 ^ 3))) g ∈
          (reduceMod (2 ^ 3)).range

/-- Concrete modulus-16 witness refuting both the Gram and pointwise readings of Lemma 2.3(3)
(`E-206`). -/
theorem Printed.sixteen_test :
    ∃ g : GL (Fin 4) (ZMod (2 ^ 4)),
      g.val = !![1, 8, 0, 0; 0, 1, 0, 0; 0, 8, 1, 0; 0, 0, 0, 1] ∧
      g ∈ SOFMod (ZMod (2 ^ 4)) ∧
      GeneralLinearGroup.map (ZMod.castHom (pow_dvd_pow 2 (by decide : 3 ≤ 4))
        (ZMod (2 ^ 3))) g ∈ (reduceMod (2 ^ 3)).range ∧
      g ∉ (reduceMod (2 ^ 4)).range := by
  let W : Matrix (Fin 4) (Fin 4) (ZMod (2 ^ 4)) :=
    !![1, 8, 0, 0; 0, 1, 0, 0; 0, 8, 1, 0; 0, 0, 0, 1]
  have hWW : W * W = 1 := by decide
  let g : GL (Fin 4) (ZMod (2 ^ 4)) := ⟨W, W, hWW, hWW⟩
  refine ⟨g, rfl, ?_, ?_, ?_⟩
  · rw [mem_SOFMod_iff]
    exact ⟨show W.det = 1 by decide,
      show Wᵀ * descartesGram (ZMod (2 ^ 4)) * W = descartesGram (ZMod (2 ^ 4)) by decide⟩
  · refine ⟨1, ?_⟩
    rw [map_one]
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [g, W, Matrix.GeneralLinearGroup.map, RingHom.mapMatrix_apply, Matrix.map_apply] <;>
      decide
  · rintro ⟨γ, hγ⟩
    let u : Fin 4 → ℤ := ![1, 1, 0, 0]
    let w : Fin 4 → ℤ := γ.val.val.mulVec u
    have hF : descartesForm w = 0 := by
      have hu : descartesForm u = 0 := by decide
      rw [show w = γ.val.val.mulVec u from rfl,
        descartesForm_mulVec_of_mem_apollonianGroup (mem_Gamma_iff.1 γ.prop).1, hu]
    have hM : (Int.castRingHom (ZMod (2 ^ 4))).mapMatrix γ.val.val = W := congrArg Units.val hγ
    have hw_mod : ∀ i : Fin 4, (w i : ZMod (2 ^ 4)) = W.mulVec (fun j => (u j : ZMod (2 ^ 4))) i := by
      intro i
      simp only [w, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Int.cast_add, Int.cast_mul]
      have hent : ∀ j : Fin 4, (γ.val.val i j : ZMod (2 ^ 4)) = W i j := fun j => by
        have := congrFun (congrFun hM i) j
        simpa only [RingHom.mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom] using this
      simp only [hent]
    have hdvd : ∀ (i : Fin 4) (c : ℤ),
        W.mulVec (fun j => (u j : ZMod (2 ^ 4))) i = (c : ZMod (2 ^ 4)) →
        ∃ t : ℤ, w i = c + 16 * t := by
      intro i c hc
      have hsub : ((w i - c : ℤ) : ZMod (2 ^ 4)) = 0 := by
        rw [Int.cast_sub, hw_mod i, hc, sub_self]
      have hd : ((2 ^ 4 : ℕ) : ℤ) ∣ (w i - c) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hsub
      obtain ⟨t, ht⟩ := hd
      exact ⟨t, by norm_num at ht; omega⟩
    obtain ⟨t0, ht0⟩ := hdvd 0 9 (by decide)
    obtain ⟨t1, ht1⟩ := hdvd 1 1 (by decide)
    obtain ⟨t2, ht2⟩ := hdvd 2 8 (by decide)
    obtain ⟨t3, ht3⟩ := hdvd 3 0 (by decide)
    have hmod : descartesForm w =
        -32 + 64 * (8 * t0 ^ 2 + 8 * t1 ^ 2 + 8 * t2 ^ 2 + 8 * t3 ^ 2 -
          8 * t1 - t2 - 9 * t3 - 4 * (t0 + t1 + t2 + t3) ^ 2) := by
      simp only [descartesForm, ht0, ht1, ht2, ht3]
      ring
    rw [hF] at hmod
    omega

/-- False as printed at $\ell = 4$ (errata `E-206`): explicit witness
$W = I + 8(E_{01} + E_{21}) \in \mathrm{SO}_F(\mathbb{Z}/16)$ reduces to $I \bmod 8$
but is not in `(reduceMod 16).range` (`Printed.sixteen_test`). -/
theorem Printed.lemma_2_3_3_two_false : ¬ Printed.lemma_2_3_3_two := by
  intro H
  obtain ⟨g, _, hSOF, h8, h16⟩ := Printed.sixteen_test
  exact h16 ((H 4 (by decide) g).2 ⟨hSOF, h8⟩)

/-- False as printed at $\ell = 4$ under pointwise form preservation (`E-206`, same witness
`Printed.sixteen_test`). -/
theorem Printed.lemma_2_3_3_two_form_false : ¬ Printed.lemma_2_3_3_two_form := by
  intro H
  obtain ⟨g, _, hSOF, h8, h16⟩ := Printed.sixteen_test
  obtain ⟨hdet, hgram⟩ := mem_SOFMod_iff.1 hSOF
  have hform : ∀ v : Fin 4 → ZMod (2 ^ 4),
      let w := g.val.mulVec v
      w ⬝ᵥ (descartesGram _).mulVec w = v ⬝ᵥ (descartesGram _).mulVec v := by
    intro v
    calc (g.val.mulVec v) ⬝ᵥ (descartesGram _).mulVec (g.val.mulVec v)
        = (v ᵥ* g.valᵀ) ⬝ᵥ (descartesGram _).mulVec (g.val.mulVec v) := by
          rw [Matrix.vecMul_transpose]
      _ = v ⬝ᵥ g.valᵀ.mulVec ((descartesGram _).mulVec (g.val.mulVec v)) := by
          rw [← Matrix.dotProduct_mulVec]
      _ = v ⬝ᵥ (g.valᵀ * descartesGram _ * g.val).mulVec v := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = v ⬝ᵥ (descartesGram _).mulVec v := by rw [hgram]
  exact h16 ((H 4 (by decide) g).2 ⟨⟨hdet, hform⟩, h8⟩)

section FiveTestHelpers

private def inv5 (x : ZMod 5) : ZMod 5 := x ^ 3

private theorem mul_inv5 {x : ZMod 5} (hx : x ≠ 0) : x * inv5 x = 1 := by
  fin_cases x
  · exact absurd rfl hx
  all_goals decide

private theorem inv5_mul {x : ZMod 5} (hx : x ≠ 0) : inv5 x * x = 1 := by
  rw [mul_comm]
  exact mul_inv5 hx

private theorem zmod5_sq_eq_one {x : ZMod 5} (h : x ^ 2 = 1) : x = 1 ∨ x = -1 := by
  have hall : ∀ y : ZMod 5, y ^ 2 = 1 → y = 1 ∨ y = -1 := by decide
  exact hall x h

private theorem zmod5_neg_sq_eq_zero {x : ZMod 5} (h : x * (-x) = 0) : x = 0 := by
  have hall : ∀ y : ZMod 5, y * (-y) = 0 → y = 0 := by decide
  exact hall x h

private theorem gl_mul_inv {n : ℕ} (A : GL (Fin n) (ZMod 5)) : A.val * (A⁻¹).val = 1 :=
  A.val_inv

private theorem gl_inv_mul {n : ℕ} (A : GL (Fin n) (ZMod 5)) : (A⁻¹).val * A.val = 1 :=
  A.inv_val

private theorem sl2_inv_val5 (g : SpecialLinearGroup (Fin 2) (ZMod 5)) :
    (g⁻¹ : SpecialLinearGroup (Fin 2) (ZMod 5)).val =
      !![g.val 1 1, -g.val 0 1; -g.val 1 0, g.val 0 0] := by
  have hdet : g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 = 1 := by
    have := g.prop; rwa [Matrix.det_fin_two] at this
  have hmul : g.val * !![g.val 1 1, -g.val 0 1; -g.val 1 0, g.val 0 0] = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination hdet
    · ring
    · ring
    · linear_combination hdet
  have h1 : (g⁻¹).val * g.val = 1 := by
    have := congrArg Subtype.val (inv_mul_cancel g)
    simpa only [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_one] using this
  calc (g⁻¹).val
      = (g⁻¹).val * (g.val * !![g.val 1 1, -g.val 0 1; -g.val 1 0, g.val 0 0]) := by
        rw [hmul, Matrix.mul_one]
    _ = ((g⁻¹).val * g.val) * !![g.val 1 1, -g.val 0 1; -g.val 1 0, g.val 0 0] := by
        rw [Matrix.mul_assoc]
    _ = !![g.val 1 1, -g.val 0 1; -g.val 1 0, g.val 0 0] := by rw [h1, Matrix.one_mul]

private def sl2ToGL5 (g : SpecialLinearGroup (Fin 2) (ZMod 5)) : GL (Fin 2) (ZMod 5) :=
  ⟨g.val, (g⁻¹).val,
    by
      have := congrArg Subtype.val (mul_inv_cancel g)
      simpa only [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_one] using this,
    by
      have := congrArg Subtype.val (inv_mul_cancel g)
      simpa only [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_one] using this⟩

private theorem sl2ToGL5_val (g : SpecialLinearGroup (Fin 2) (ZMod 5)) :
    (sl2ToGL5 g).val = g.val := rfl

private theorem sl2ToGL5_one : sl2ToGL5 1 = 1 := Units.ext rfl

private theorem sl2ToGL5_mul (g h : SpecialLinearGroup (Fin 2) (ZMod 5)) :
    sl2ToGL5 (g * h) = sl2ToGL5 g * sl2ToGL5 h := Units.ext rfl

private theorem sl2ToGL5_inv (g : SpecialLinearGroup (Fin 2) (ZMod 5)) :
    sl2ToGL5 g⁻¹ = (sl2ToGL5 g)⁻¹ := Units.ext rfl

private theorem card_units_zmod5 : Nat.card (ZMod 5)ˣ = 4 := by
  let e : (ZMod 5)ˣ ≃ {x : ZMod 5 // x ≠ 0} :=
    { toFun := fun u => ⟨u.val, by
        intro h
        have h1 := u.val_inv
        rw [h, zero_mul] at h1
        exact absurd h1 (by decide)⟩
      invFun := fun x => ⟨x.val, inv5 x.val, mul_inv5 x.prop, inv5_mul x.prop⟩
      left_inv := fun _ => Units.ext rfl
      right_inv := fun _ => Subtype.ext rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  decide

private theorem card_SL2_zmod5 : Nat.card (SpecialLinearGroup (Fin 2) (ZMod 5)) = 120 := by
  let NZ := {p : ZMod 5 × ZMod 5 // p ≠ (0, 0)}
  have hNZ : Nat.card NZ = 24 := by
    rw [Nat.card_eq_fintype_card]
    decide
  let e : SpecialLinearGroup (Fin 2) (ZMod 5) ≃ NZ × ZMod 5 :=
    { toFun := fun M =>
        ⟨⟨(M.val 0 0, M.val 0 1), by
          intro h
          have h0 : M.val 0 0 = 0 := congrArg Prod.fst h
          have h1 : M.val 0 1 = 0 := congrArg Prod.snd h
          have hdet := M.prop
          rw [Matrix.det_fin_two, h0, h1] at hdet
          simp only [zero_mul, sub_zero] at hdet
          exact absurd hdet (by decide)⟩,
          if M.val 0 0 = 0 then M.val 1 1 else M.val 1 0⟩
      invFun := fun ⟨⟨⟨a, b⟩, hnz⟩, t⟩ =>
        if ha : a = 0 then
          have hb : b ≠ 0 := by
            intro hb
            exact hnz (Prod.ext ha hb)
          ⟨!![0, b; -inv5 b, t], by
            rw [Matrix.det_fin_two_of]
            calc 0 * t - b * (-inv5 b) = b * inv5 b := by ring
              _ = 1 := mul_inv5 hb⟩
        else
          ⟨!![a, b; t, (1 + b * t) * inv5 a], by
            rw [Matrix.det_fin_two_of]
            calc a * ((1 + b * t) * inv5 a) - b * t
                = (1 + b * t) * (a * inv5 a) - b * t := by ring
              _ = 1 := by rw [mul_inv5 ha]; ring⟩
      left_inv := fun M => by
        have hdet : M.val 0 0 * M.val 1 1 - M.val 0 1 * M.val 1 0 = 1 := by
          have := M.prop; rwa [Matrix.det_fin_two] at this
        by_cases ha : M.val 0 0 = 0
        · have hb : M.val 0 1 ≠ 0 := by
            intro hb; rw [ha, hb] at hdet; simp only [zero_mul, sub_zero] at hdet
            exact absurd hdet (by decide)
          apply Subtype.ext
          change (if ha' : M.val 0 0 = 0 then
              (⟨!![0, M.val 0 1; -inv5 (M.val 0 1),
                if M.val 0 0 = 0 then M.val 1 1 else M.val 1 0], _⟩ :
                SpecialLinearGroup (Fin 2) (ZMod 5))
            else _).val = M.val
          simp only [ha, ↓reduceDIte, ↓reduceIte]
          ext i j; fin_cases i <;> fin_cases j <;> simp [ha]
          calc -inv5 (M.val 0 1)
              = -(1 * inv5 (M.val 0 1)) := by ring
            _ = -((-(M.val 0 1 * M.val 1 0)) * inv5 (M.val 0 1)) := by
                congr 2; rw [ha] at hdet; linear_combination -hdet
            _ = M.val 1 0 * (M.val 0 1 * inv5 (M.val 0 1)) := by ring
            _ = M.val 1 0 := by rw [mul_inv5 hb, mul_one]
        · apply Subtype.ext
          change (if ha' : M.val 0 0 = 0 then _
            else (⟨!![M.val 0 0, M.val 0 1;
              if M.val 0 0 = 0 then M.val 1 1 else M.val 1 0,
              (1 + M.val 0 1 * (if M.val 0 0 = 0 then M.val 1 1 else M.val 1 0)) *
                inv5 (M.val 0 0)], _⟩ :
              SpecialLinearGroup (Fin 2) (ZMod 5))).val = M.val
          simp only [ha, ↓reduceDIte, ↓reduceIte]
          ext i j; fin_cases i <;> fin_cases j <;> simp
          calc (1 + M.val 0 1 * M.val 1 0) * inv5 (M.val 0 0)
              = (M.val 0 0 * M.val 1 1) * inv5 (M.val 0 0) := by
                congr 1; linear_combination -hdet
            _ = M.val 1 1 * (M.val 0 0 * inv5 (M.val 0 0)) := by ring
            _ = M.val 1 1 := by rw [mul_inv5 ha, mul_one]
      right_inv := fun ⟨⟨⟨a, b⟩, hnz⟩, t⟩ => by
        by_cases ha : a = 0
        · subst ha; simp
        · simp [ha] }
  rw [Nat.card_congr e, Nat.card_prod, hNZ, Nat.card_zmod]

private def diagUnit5 (u : (ZMod 5)ˣ) : GL (Fin 2) (ZMod 5) :=
  ⟨!![u.val, 0; 0, 1], !![u⁻¹.val, 0; 0, 1],
    by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two],
    by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

private theorem det_diagUnit5 (u : (ZMod 5)ˣ) : (diagUnit5 u).val.det = u.val := by
  simp [diagUnit5, Matrix.det_fin_two_of]

private theorem diagUnit5_mul (u v : (ZMod 5)ˣ) :
    diagUnit5 u * diagUnit5 v = diagUnit5 (u * v) := by
  apply Units.ext
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [diagUnit5, Matrix.mul_apply, Fin.sum_univ_two]

private theorem diagUnit5_one : diagUnit5 1 = 1 := by
  apply Units.ext
  ext i j; fin_cases i <;> fin_cases j <;> simp [diagUnit5]

private theorem card_GL2_zmod5 : Nat.card (GL (Fin 2) (ZMod 5)) = 480 := by
  let e : GL (Fin 2) (ZMod 5) ≃ SpecialLinearGroup (Fin 2) (ZMod 5) × (ZMod 5)ˣ :=
    { toFun := fun M =>
        let u : (ZMod 5)ˣ := Matrix.GeneralLinearGroup.det M
        ⟨⟨(diagUnit5 u⁻¹).val * M.val, by
          rw [Matrix.det_mul, det_diagUnit5]
          exact u.inv_val⟩, u⟩
      invFun := fun ⟨S, u⟩ => diagUnit5 u * sl2ToGL5 S
      left_inv := fun M => by
        apply Units.ext
        change (diagUnit5 (Matrix.GeneralLinearGroup.det M)).val *
            ((diagUnit5 (Matrix.GeneralLinearGroup.det M)⁻¹).val * M.val) = M.val
        rw [← Matrix.mul_assoc, ← Units.val_mul, diagUnit5_mul, mul_inv_cancel, diagUnit5_one,
          Units.val_one, Matrix.one_mul]
      right_inv := fun ⟨S, u⟩ => by
        have hdet : Matrix.GeneralLinearGroup.det (diagUnit5 u * sl2ToGL5 S) = u := by
          apply Units.ext
          change ((diagUnit5 u).val * S.val).det = u.val
          rw [Matrix.det_mul, det_diagUnit5, S.prop, mul_one]
        apply Prod.ext
        · apply Subtype.ext
          change (diagUnit5 (Matrix.GeneralLinearGroup.det (diagUnit5 u * sl2ToGL5 S))⁻¹).val *
              ((diagUnit5 u).val * S.val) = S.val
          rw [hdet, ← Matrix.mul_assoc, ← Units.val_mul, diagUnit5_mul, inv_mul_cancel,
            diagUnit5_one, Units.val_one, Matrix.one_mul]
        · exact hdet }
  rw [Nat.card_congr e, Nat.card_prod, card_SL2_zmod5, card_units_zmod5]

private def G2 : Matrix (Fin 4) (Fin 4) (ZMod 5) :=
  !![0, 0, 0, 1; 0, 0, -1, 0; 0, -1, 0, 0; 1, 0, 0, 0]

private def Gdet5 : Matrix (Fin 4) (Fin 4) (ZMod 5) :=
  !![0, 0, 0, 3; 0, 0, 2, 0; 0, 2, 0, 0; 3, 0, 0, 0]

private theorem Gdet5_eq : Gdet5 = (3 : ZMod 5) • G2 := by decide
private theorem G2_eq : G2 = (2 : ZMod 5) • Gdet5 := by decide

private def P5Mat : Matrix (Fin 4) (Fin 4) (ZMod 5) :=
  !![4, 4, 0, 0; 3, 0, 2, 3; 2, 0, 2, 3; 3, 4, 2, 2]

private def P5InvMat : Matrix (Fin 4) (Fin 4) (ZMod 5) :=
  !![0, 1, 4, 0; 4, 4, 1, 0; 1, 1, 3, 4; 1, 2, 4, 4]

private theorem P5_mul_inv : P5Mat * P5InvMat = 1 := by decide
private theorem P5Inv_mul : P5InvMat * P5Mat = 1 := by decide
private theorem P5_gram : P5Matᵀ * Gdet5 * P5Mat = descartesGram (ZMod 5) := by decide

private def P5Unit : GL (Fin 4) (ZMod 5) := ⟨P5Mat, P5InvMat, P5_mul_inv, P5Inv_mul⟩

private def SOdet5 : Subgroup (GL (Fin 4) (ZMod 5)) where
  carrier := {h | h.val.det = 1 ∧ h.valᵀ * G2 * h.val = G2}
  mul_mem' := by
    rintro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
    refine ⟨?_, ?_⟩
    · rw [Units.val_mul, Matrix.det_mul, ha1, hb1, mul_one]
    · calc (a * b).valᵀ * G2 * (a * b).val
          = b.valᵀ * (a.valᵀ * G2 * a.val) * b.val := by
            simp only [Units.val_mul, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = G2 := by rw [ha2, hb2]
  one_mem' := ⟨by rw [Units.val_one, Matrix.det_one],
    by rw [Units.val_one, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]⟩
  inv_mem' := by
    rintro a ⟨ha1, ha2⟩
    have hinv : a.val * (a⁻¹).val = 1 := a.mul_inv
    refine ⟨?_, ?_⟩
    · have h := congrArg Matrix.det hinv
      rw [Matrix.det_mul, Matrix.det_one, ha1, one_mul] at h
      exact h
    · have hT : (a⁻¹).valᵀ * a.valᵀ = 1 := by
        rw [← Matrix.transpose_mul, hinv, Matrix.transpose_one]
      calc (a⁻¹).valᵀ * G2 * (a⁻¹).val
          = (a⁻¹).valᵀ * (a.valᵀ * G2 * a.val) * (a⁻¹).val := by rw [ha2]
        _ = ((a⁻¹).valᵀ * a.valᵀ) * G2 * (a.val * (a⁻¹).val) := by
            simp only [Matrix.mul_assoc]
        _ = G2 := by rw [hT, hinv, Matrix.one_mul, Matrix.mul_one]

private theorem SOFMod5_equiv_SOdet5 : Nonempty (SOFMod (ZMod 5) ≃ SOdet5) := by
  have hdetP : P5Mat.det * P5InvMat.det = 1 := by
    rw [← Matrix.det_mul, P5_mul_inv, Matrix.det_one]
  have hP5_inv_gram : P5InvMatᵀ * descartesGram (ZMod 5) * P5InvMat = Gdet5 := by
    calc P5InvMatᵀ * descartesGram (ZMod 5) * P5InvMat
        = P5InvMatᵀ * (P5Matᵀ * Gdet5 * P5Mat) * P5InvMat := by rw [P5_gram]
      _ = (P5Mat * P5InvMat)ᵀ * Gdet5 * (P5Mat * P5InvMat) := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Gdet5 := by rw [P5_mul_inv, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  have hfwd : ∀ g : GL (Fin 4) (ZMod 5), g ∈ SOFMod (ZMod 5) →
      P5Unit * g * P5Unit⁻¹ ∈ SOdet5 := by
    intro g hg
    obtain ⟨hdet, hgram⟩ := mem_SOFMod_iff.1 hg
    refine ⟨?_, ?_⟩
    · show (P5Mat * g.val * P5InvMat).det = 1
      rw [Matrix.det_mul, Matrix.det_mul, hdet, mul_one, hdetP]
    · show (P5Mat * g.val * P5InvMat)ᵀ * G2 * (P5Mat * g.val * P5InvMat) = G2
      have hGdet : (P5Mat * g.val * P5InvMat)ᵀ * Gdet5 * (P5Mat * g.val * P5InvMat) = Gdet5 := by
        calc (P5Mat * g.val * P5InvMat)ᵀ * Gdet5 * (P5Mat * g.val * P5InvMat)
            = P5InvMatᵀ * (g.valᵀ * (P5Matᵀ * Gdet5 * P5Mat) * g.val) * P5InvMat := by
              simp only [Matrix.transpose_mul, Matrix.mul_assoc]
          _ = P5InvMatᵀ * descartesGram (ZMod 5) * P5InvMat := by rw [P5_gram, hgram]
          _ = Gdet5 := hP5_inv_gram
      rw [G2_eq, Matrix.mul_smul, Matrix.smul_mul, hGdet]
  have hbwd : ∀ h : GL (Fin 4) (ZMod 5), h ∈ SOdet5 →
      P5Unit⁻¹ * h * P5Unit ∈ SOFMod (ZMod 5) := by
    intro h hh
    obtain ⟨hdet, hgram⟩ := hh
    rw [mem_SOFMod_iff]
    refine ⟨?_, ?_⟩
    · show (P5InvMat * h.val * P5Mat).det = 1
      rw [Matrix.det_mul, Matrix.det_mul, hdet, mul_one, mul_comm, hdetP]
    · show (P5InvMat * h.val * P5Mat)ᵀ * descartesGram (ZMod 5) *
          (P5InvMat * h.val * P5Mat) = descartesGram (ZMod 5)
      have hGdet : h.valᵀ * Gdet5 * h.val = Gdet5 := by
        rw [Gdet5_eq, Matrix.mul_smul, Matrix.smul_mul, hgram]
      calc (P5InvMat * h.val * P5Mat)ᵀ * descartesGram (ZMod 5) * (P5InvMat * h.val * P5Mat)
          = P5Matᵀ * (h.valᵀ * (P5InvMatᵀ * descartesGram (ZMod 5) * P5InvMat) * h.val) * P5Mat := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = P5Matᵀ * Gdet5 * P5Mat := by rw [hP5_inv_gram, hGdet]
        _ = descartesGram (ZMod 5) := P5_gram
  exact ⟨{
    toFun := fun g => ⟨P5Unit * g.val * P5Unit⁻¹, hfwd g.val g.prop⟩
    invFun := fun h => ⟨P5Unit⁻¹ * h.val * P5Unit, hbwd h.val h.prop⟩
    left_inv := fun g => Subtype.ext (by simp [mul_assoc])
    right_inv := fun h => Subtype.ext (by simp [mul_assoc]) }⟩

private def vecToMat2 (v : Fin 4 → ZMod 5) : Matrix (Fin 2) (Fin 2) (ZMod 5) :=
  !![v 0, v 1; v 2, v 3]

private def mat2ToVec (X : Matrix (Fin 2) (Fin 2) (ZMod 5)) : Fin 4 → ZMod 5 :=
  ![X 0 0, X 0 1, X 1 0, X 1 1]

private theorem vecToMat2_mat2ToVec (X : Matrix (Fin 2) (Fin 2) (ZMod 5)) :
    vecToMat2 (mat2ToVec X) = X := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private theorem mat2ToVec_vecToMat2 (v : Fin 4 → ZMod 5) :
    mat2ToVec (vecToMat2 v) = v := by
  ext i; fin_cases i <;> rfl

private def lrMat (A B : Matrix (Fin 2) (Fin 2) (ZMod 5)) : Matrix (Fin 4) (Fin 4) (ZMod 5) :=
  !![A 0 0 * B 0 0, A 0 0 * B 1 0, A 0 1 * B 0 0, A 0 1 * B 1 0;
     A 0 0 * B 0 1, A 0 0 * B 1 1, A 0 1 * B 0 1, A 0 1 * B 1 1;
     A 1 0 * B 0 0, A 1 0 * B 1 0, A 1 1 * B 0 0, A 1 1 * B 1 0;
     A 1 0 * B 0 1, A 1 0 * B 1 1, A 1 1 * B 0 1, A 1 1 * B 1 1]

private theorem lrMat_mulVec (A B X : Matrix (Fin 2) (Fin 2) (ZMod 5)) :
    vecToMat2 ((lrMat A B).mulVec (mat2ToVec X)) = A * X * B := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [vecToMat2, mat2ToVec, lrMat, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.sum_univ_four] <;> ring

private theorem lrMat_one : lrMat 1 1 = 1 := by decide

private theorem lrMat_mul (A1 A2 B1 B2 : Matrix (Fin 2) (Fin 2) (ZMod 5)) :
    lrMat A1 B1 * lrMat A2 B2 = lrMat (A1 * A2) (B2 * B1) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [lrMat, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_four] <;> ring

private theorem lrMat_left_det (A : Matrix (Fin 2) (Fin 2) (ZMod 5)) :
    (lrMat A 1).det = A.det ^ 2 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    Fin.succAbove, lrMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.one_apply, Matrix.det_fin_two]
  norm_num
  ring

private theorem lrMat_right_det (B : Matrix (Fin 2) (Fin 2) (ZMod 5)) :
    (lrMat 1 B).det = B.det ^ 2 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    Fin.succAbove, lrMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.one_apply, Matrix.det_fin_two]
  norm_num
  ring

private theorem lrMat_det (A B : Matrix (Fin 2) (Fin 2) (ZMod 5)) :
    (lrMat A B).det = A.det ^ 2 * B.det ^ 2 := by
  have h : lrMat A B = lrMat A 1 * lrMat 1 B := by
    rw [lrMat_mul, Matrix.mul_one, Matrix.mul_one]
  rw [h, Matrix.det_mul, lrMat_left_det, lrMat_right_det]

private theorem lrMat_left_orth (A : Matrix (Fin 2) (Fin 2) (ZMod 5)) :
    (lrMat A 1)ᵀ * G2 * lrMat A 1 = A.det • G2 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [lrMat, G2, Matrix.mul_apply, Matrix.det_fin_two, Fin.sum_univ_four] <;> ring

private theorem lrMat_right_orth (B : Matrix (Fin 2) (Fin 2) (ZMod 5)) :
    (lrMat 1 B)ᵀ * G2 * lrMat 1 B = B.det • G2 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [lrMat, G2, Matrix.mul_apply, Matrix.det_fin_two, Fin.sum_univ_four] <;> ring

private theorem lrMat_orth (A B : Matrix (Fin 2) (Fin 2) (ZMod 5)) :
    (lrMat A B)ᵀ * G2 * lrMat A B = (A.det * B.det) • G2 := by
  have h : lrMat A B = lrMat A 1 * lrMat 1 B := by
    rw [lrMat_mul, Matrix.mul_one, Matrix.mul_one]
  rw [h, Matrix.transpose_mul]
  calc (lrMat 1 B)ᵀ * (lrMat A 1)ᵀ * G2 * (lrMat A 1 * lrMat 1 B)
      = (lrMat 1 B)ᵀ * ((lrMat A 1)ᵀ * G2 * lrMat A 1) * lrMat 1 B := by
        simp only [Matrix.mul_assoc]
    _ = (lrMat 1 B)ᵀ * (A.det • G2) * lrMat 1 B := by rw [lrMat_left_orth]
    _ = A.det • ((lrMat 1 B)ᵀ * G2 * lrMat 1 B) := by
        rw [Matrix.mul_smul, Matrix.smul_mul]
    _ = (A.det * B.det) • G2 := by rw [lrMat_right_orth, smul_smul]

private def lrUnit (A B : GL (Fin 2) (ZMod 5)) : GL (Fin 4) (ZMod 5) :=
  ⟨lrMat A.val B.val, lrMat (A⁻¹).val (B⁻¹).val,
    by rw [lrMat_mul, gl_mul_inv, gl_inv_mul, lrMat_one],
    by rw [lrMat_mul, gl_inv_mul, gl_mul_inv, lrMat_one]⟩

private theorem lrUnit_mul (A1 A2 B1 B2 : GL (Fin 2) (ZMod 5)) :
    lrUnit A1 B1 * lrUnit A2 B2 = lrUnit (A1 * A2) (B2 * B1) :=
  Units.ext (lrMat_mul A1.val A2.val B1.val B2.val)

private theorem lrUnit_one : lrUnit 1 1 = 1 :=
  Units.ext lrMat_one

private def matAction (h : GL (Fin 4) (ZMod 5)) (X : Matrix (Fin 2) (Fin 2) (ZMod 5)) :
    Matrix (Fin 2) (Fin 2) (ZMod 5) :=
  vecToMat2 (h.val.mulVec (mat2ToVec X))

private theorem matAction_mul (h1 h2 : GL (Fin 4) (ZMod 5)) (X : Matrix (Fin 2) (Fin 2) (ZMod 5)) :
    matAction (h1 * h2) X = matAction h1 (matAction h2 X) := by
  simp only [matAction, Units.val_mul, ← Matrix.mulVec_mulVec, mat2ToVec_vecToMat2]

private theorem matAction_one (X : Matrix (Fin 2) (Fin 2) (ZMod 5)) :
    matAction 1 X = X := by
  simp only [matAction, Units.val_one, Matrix.one_mulVec, vecToMat2_mat2ToVec]

private theorem matAction_lrUnit (A B : GL (Fin 2) (ZMod 5)) (X : Matrix (Fin 2) (Fin 2) (ZMod 5)) :
    matAction (lrUnit A B) X = A.val * X * B.val :=
  lrMat_mulVec A.val B.val X

private theorem eq_of_matAction_eq {h1 h2 : GL (Fin 4) (ZMod 5)}
    (H : ∀ X, matAction h1 X = matAction h2 X) : h1 = h2 := by
  apply Units.ext
  apply Matrix.ext_of_mulVec_single
  intro j
  have hv := congrArg mat2ToVec (H (vecToMat2 (Pi.single j 1)))
  simpa only [matAction, mat2ToVec_vecToMat2] using hv

private theorem matAction_add (h : GL (Fin 4) (ZMod 5)) (X Y : Matrix (Fin 2) (Fin 2) (ZMod 5)) :
    matAction h (X + Y) = matAction h X + matAction h Y := by
  have h1 : mat2ToVec (X + Y) = mat2ToVec X + mat2ToVec Y := by
    ext i; fin_cases i <;> rfl
  simp only [matAction, h1, Matrix.mulVec_add]
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private theorem matAction_smul (h : GL (Fin 4) (ZMod 5)) (c : ZMod 5)
    (X : Matrix (Fin 2) (Fin 2) (ZMod 5)) :
    matAction h (c • X) = c • matAction h X := by
  have h1 : mat2ToVec (c • X) = c • mat2ToVec X := by
    ext i; fin_cases i <;> rfl
  simp only [matAction, h1, Matrix.mulVec_smul]
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private def bilin2 (X Y : Matrix (Fin 2) (Fin 2) (ZMod 5)) : ZMod 5 :=
  X 0 0 * Y 1 1 + X 1 1 * Y 0 0 - X 0 1 * Y 1 0 - X 1 0 * Y 0 1

private theorem bilin2_eq_dot (X Y : Matrix (Fin 2) (Fin 2) (ZMod 5)) :
    bilin2 X Y = mat2ToVec X ⬝ᵥ G2.mulVec (mat2ToVec Y) := by
  simp [bilin2, mat2ToVec, G2, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  ring

private theorem bilin2_self (X : Matrix (Fin 2) (Fin 2) (ZMod 5)) :
    bilin2 X X = 2 * X.det := by
  simp [bilin2, Matrix.det_fin_two]
  ring

private theorem bilin2_matAction {h : GL (Fin 4) (ZMod 5)} (hh : h ∈ SOdet5)
    (X Y : Matrix (Fin 2) (Fin 2) (ZMod 5)) :
    bilin2 (matAction h X) (matAction h Y) = bilin2 X Y := by
  rw [bilin2_eq_dot, bilin2_eq_dot]
  simp only [matAction, mat2ToVec_vecToMat2]
  calc (h.val.mulVec (mat2ToVec X)) ⬝ᵥ G2.mulVec (h.val.mulVec (mat2ToVec Y))
      = (mat2ToVec X ᵥ* h.valᵀ) ⬝ᵥ G2.mulVec (h.val.mulVec (mat2ToVec Y)) := by
        rw [Matrix.vecMul_transpose]
    _ = mat2ToVec X ⬝ᵥ h.valᵀ.mulVec (G2.mulVec (h.val.mulVec (mat2ToVec Y))) := by
        rw [← Matrix.dotProduct_mulVec]
    _ = mat2ToVec X ⬝ᵥ (h.valᵀ * G2 * h.val).mulVec (mat2ToVec Y) := by
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = mat2ToVec X ⬝ᵥ G2.mulVec (mat2ToVec Y) := by rw [hh.2]

private theorem det_matAction {h : GL (Fin 4) (ZMod 5)} (hh : h ∈ SOdet5)
    (X : Matrix (Fin 2) (Fin 2) (ZMod 5)) :
    (matAction h X).det = X.det := by
  have hb := bilin2_matAction hh X X
  rw [bilin2_self, bilin2_self] at hb
  have h3 := congrArg (fun z : ZMod 5 => (3 : ZMod 5) * z) hb
  have h32 : (3 : ZMod 5) * 2 = 1 := by decide
  simpa only [← mul_assoc, h32, one_mul] using h3

private def E01Mat : Matrix (Fin 2) (Fin 2) (ZMod 5) := !![0, 1; 0, 0]
private def E10Mat : Matrix (Fin 2) (Fin 2) (ZMod 5) := !![0, 0; 1, 0]
private def D0Mat : Matrix (Fin 2) (Fin 2) (ZMod 5) := !![1, 0; 0, -1]

private theorem exists_conj_E01 (N : Matrix (Fin 2) (Fin 2) (ZMod 5))
    (hN0 : N ≠ 0) (htr : N 0 0 + N 1 1 = 0) (hdet : N.det = 0) :
    ∃ P : GL (Fin 2) (ZMod 5), P⁻¹.val * N * P.val = E01Mat := by
  have h11 : N 1 1 = -N 0 0 := eq_neg_of_add_eq_zero_right htr
  rw [Matrix.det_fin_two, h11] at hdet
  by_cases h10 : N 1 0 = 0
  · rw [h10, mul_zero, sub_zero] at hdet
    have h00 : N 0 0 = 0 := zmod5_neg_sq_eq_zero hdet
    have h11z : N 1 1 = 0 := by rw [h11, h00, neg_zero]
    have h01 : N 0 1 ≠ 0 := by
      intro h01
      apply hN0
      ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11z]
    let P : GL (Fin 2) (ZMod 5) :=
      ⟨!![N 0 1, 0; 0, 1], !![inv5 (N 0 1), 0; 0, 1],
        by ext i j; fin_cases i <;> fin_cases j <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two, mul_inv5 h01],
        by ext i j; fin_cases i <;> fin_cases j <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two, inv5_mul h01]⟩
    refine ⟨P, ?_⟩
    have hNP : N * P.val = P.val * E01Mat := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [P, E01Mat, h00, h10, h11z, Matrix.mul_apply, Fin.sum_univ_two]
    calc P⁻¹.val * N * P.val = P⁻¹.val * (N * P.val) := by rw [Matrix.mul_assoc]
      _ = P⁻¹.val * (P.val * E01Mat) := by rw [hNP]
      _ = (P⁻¹.val * P.val) * E01Mat := by rw [Matrix.mul_assoc]
      _ = E01Mat := by rw [gl_inv_mul, Matrix.one_mul]
  · let P : GL (Fin 2) (ZMod 5) :=
      ⟨!![N 0 0, 1; N 1 0, 0], !![0, inv5 (N 1 0); 1, -N 0 0 * inv5 (N 1 0)],
        by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two, mul_inv5 h10],
        by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two, inv5_mul h10]
          have hcancel : N 0 0 * (inv5 (N 1 0) * N 1 0) = N 0 0 := by rw [inv5_mul h10, mul_one]
          linear_combination -hcancel⟩
    refine ⟨P, ?_⟩
    have hNP : N * P.val = P.val * E01Mat := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [P, E01Mat, h11, Matrix.mul_apply, Fin.sum_univ_two]
      · linear_combination -hdet
      · ring
    calc P⁻¹.val * N * P.val = P⁻¹.val * (N * P.val) := by rw [Matrix.mul_assoc]
      _ = P⁻¹.val * (P.val * E01Mat) := by rw [hNP]
      _ = (P⁻¹.val * P.val) * E01Mat := by rw [Matrix.mul_assoc]
      _ = E01Mat := by rw [gl_inv_mul, Matrix.one_mul]

private theorem lrUnit_conj_mem_SOdet5 (Q : GL (Fin 2) (ZMod 5)) :
    lrUnit Q⁻¹ Q ∈ SOdet5 := by
  have hd : Q⁻¹.val.det * Q.val.det = 1 := by
    rw [← Matrix.det_mul, gl_inv_mul, Matrix.det_one]
  refine ⟨?_, ?_⟩
  · show (lrMat Q⁻¹.val Q.val).det = 1
    rw [lrMat_det]
    calc Q⁻¹.val.det ^ 2 * Q.val.det ^ 2 = (Q⁻¹.val.det * Q.val.det) ^ 2 := by ring
      _ = 1 := by rw [hd]; ring
  · show (lrMat Q⁻¹.val Q.val)ᵀ * G2 * lrMat Q⁻¹.val Q.val = G2
    rw [lrMat_orth, hd, one_smul]

private def psiRaw (x : SpecialLinearGroup (Fin 2) (ZMod 5) × GL (Fin 2) (ZMod 5)) : SOdet5 :=
  ⟨lrUnit (sl2ToGL5 x.1 * x.2) x.2⁻¹, by
    have hdet1 : (sl2ToGL5 x.1 * x.2).val.det * (x.2⁻¹).val.det = 1 := by
      change (x.1.val * x.2.val).det * (x.2⁻¹).val.det = 1
      rw [Matrix.det_mul, x.1.prop, one_mul, ← Matrix.det_mul, gl_mul_inv, Matrix.det_one]
    refine ⟨?_, ?_⟩
    · show (lrMat (sl2ToGL5 x.1 * x.2).val (x.2⁻¹).val).det = 1
      rw [lrMat_det]
      calc (sl2ToGL5 x.1 * x.2).val.det ^ 2 * (x.2⁻¹).val.det ^ 2
          = ((sl2ToGL5 x.1 * x.2).val.det * (x.2⁻¹).val.det) ^ 2 := by ring
        _ = 1 := by rw [hdet1]; ring
    · show (lrMat (sl2ToGL5 x.1 * x.2).val (x.2⁻¹).val)ᵀ * G2 *
          lrMat (sl2ToGL5 x.1 * x.2).val (x.2⁻¹).val = G2
      rw [lrMat_orth, hdet1, one_smul]⟩

private theorem soDet5_step_E01 (h1 : SOdet5) (hh1_one : matAction h1.val 1 = 1) :
    ∃ P1 : GL (Fin 2) (ZMod 5),
      matAction (lrUnit P1⁻¹ P1 * h1.val) 1 = 1 ∧
      matAction (lrUnit P1⁻¹ P1 * h1.val) E01Mat = E01Mat := by
  set N : Matrix (Fin 2) (Fin 2) (ZMod 5) := matAction h1.val E01Mat
  have hN0 : N ≠ 0 := by
    intro h0
    have hE : matAction h1.val⁻¹ N = E01Mat := by
      rw [← matAction_mul, inv_mul_cancel, matAction_one]
    have hZ : matAction h1.val⁻¹ 0 = 0 := by
      have := matAction_smul h1.val⁻¹ 0 0
      simpa using this
    rw [h0, hZ] at hE
    have h01 := congrFun (congrFun hE 0) 1
    revert h01; decide
  have hNtr : N 0 0 + N 1 1 = 0 := by
    have hb := bilin2_matAction h1.prop 1 E01Mat
    rw [hh1_one] at hb
    change bilin2 1 N = bilin2 1 E01Mat at hb
    have h1 : bilin2 1 E01Mat = 0 := by decide
    rw [h1] at hb
    simp only [bilin2, Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), one_mul, zero_mul, sub_zero] at hb
    linear_combination hb
  have hNdet : N.det = 0 := by
    rw [det_matAction h1.prop]
    decide
  obtain ⟨P1, hP1⟩ := exists_conj_E01 N hN0 hNtr hNdet
  refine ⟨P1, ?_, ?_⟩
  · rw [matAction_mul, hh1_one, matAction_lrUnit, Matrix.mul_one, gl_inv_mul]
  · rw [matAction_mul, matAction_lrUnit]
    exact hP1

private theorem soDet5_step_E10 (h2 : SOdet5) (hh2_one : matAction h2.val 1 = 1)
    (hh2_E01 : matAction h2.val E01Mat = E01Mat) :
    ∃ U : GL (Fin 2) (ZMod 5),
      matAction (lrUnit U U⁻¹ * h2.val) 1 = 1 ∧
      matAction (lrUnit U U⁻¹ * h2.val) E01Mat = E01Mat ∧
      matAction (lrUnit U U⁻¹ * h2.val) E10Mat = E10Mat := by
  set M : Matrix (Fin 2) (Fin 2) (ZMod 5) := matAction h2.val E10Mat
  have hMtr : M 0 0 + M 1 1 = 0 := by
    have hb := bilin2_matAction h2.prop 1 E10Mat
    rw [hh2_one] at hb
    change bilin2 1 M = bilin2 1 E10Mat at hb
    have h1 : bilin2 1 E10Mat = 0 := by decide
    rw [h1] at hb
    simp only [bilin2, Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), one_mul, zero_mul, sub_zero] at hb
    linear_combination hb
  have hM11 : M 1 1 = -M 0 0 := eq_neg_of_add_eq_zero_right hMtr
  have hM10 : M 1 0 = 1 := by
    have hb := bilin2_matAction h2.prop E01Mat E10Mat
    rw [hh2_E01] at hb
    change bilin2 E01Mat M = bilin2 E01Mat E10Mat at hb
    have h1 : bilin2 E01Mat E10Mat = -1 := by decide
    rw [h1] at hb
    simp only [bilin2, E01Mat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at hb
    linear_combination -hb
  have hM01 : M 0 1 = -(M 0 0 ^ 2) := by
    have hd : M.det = E10Mat.det := det_matAction h2.prop E10Mat
    have hd0 : E10Mat.det = 0 := by decide
    rw [Matrix.det_fin_two, hM11, hM10, hd0] at hd
    linear_combination -hd
  let U : GL (Fin 2) (ZMod 5) :=
    ⟨!![1, -M 0 0; 0, 1], !![1, M 0 0; 0, 1],
      by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
      by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
  refine ⟨U, ?_, ?_, ?_⟩
  · rw [matAction_mul, hh2_one, matAction_lrUnit, Matrix.mul_one, gl_mul_inv]
  · rw [matAction_mul, hh2_E01, matAction_lrUnit]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [U, E01Mat, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [matAction_mul, matAction_lrUnit]
    change U.val * M * U⁻¹.val = E10Mat
    have hMmat : M = !![M 0 0, -(M 0 0 ^ 2); 1, -M 0 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [hM11, hM10, hM01]
    rw [hMmat]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [U, E10Mat, Matrix.mul_apply, Fin.sum_univ_two]
    ring

private theorem mat2_decomp (X : Matrix (Fin 2) (Fin 2) (ZMod 5)) :
    X = (3 * (X 0 0 + X 1 1)) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 5)) +
        X 0 1 • E01Mat + X 1 0 • E10Mat + (3 * (X 0 0 - X 1 1)) • D0Mat := by
  have h6 : (6 : ZMod 5) = 1 := by decide
  ext i j; fin_cases i <;> fin_cases j <;> simp [E01Mat, E10Mat, D0Mat]
  · calc X 0 0 = 6 * X 0 0 := by rw [h6, one_mul]
      _ = 3 * (X 0 0 + X 1 1) + 3 * (X 0 0 - X 1 1) := by ring
  · calc X 1 1 = 6 * X 1 1 := by rw [h6, one_mul]
      _ = 3 * (X 0 0 + X 1 1) + -(3 * (X 0 0 - X 1 1)) := by ring

private theorem soDet5_eq_one_of_fix_three (h3 : SOdet5)
    (hh3_one : matAction h3.val 1 = 1)
    (hh3_E01 : matAction h3.val E01Mat = E01Mat)
    (hh3_E10 : matAction h3.val E10Mat = E10Mat) :
    h3.val = 1 := by
  have hDdet0 : (matAction h3.val D0Mat).det = D0Mat.det := det_matAction h3.prop D0Mat
  have hb1 := bilin2_matAction h3.prop 1 D0Mat
  rw [hh3_one] at hb1
  have hb2 := bilin2_matAction h3.prop E01Mat D0Mat
  rw [hh3_E01] at hb2
  have hb3 := bilin2_matAction h3.prop E10Mat D0Mat
  rw [hh3_E10] at hb3
  generalize hD_def : matAction h3.val D0Mat = D at hDdet0 hb1 hb2 hb3
  have hDtr : D 0 0 + D 1 1 = 0 := by
    have h1 : bilin2 1 D0Mat = 0 := by decide
    rw [h1] at hb1
    simp only [bilin2, Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), one_mul, zero_mul, sub_zero] at hb1
    linear_combination hb1
  have hD11 : D 1 1 = -D 0 0 := eq_neg_of_add_eq_zero_right hDtr
  have hD10 : D 1 0 = 0 := by
    have h1 : bilin2 E01Mat D0Mat = 0 := by decide
    rw [h1] at hb2
    simp only [bilin2, E01Mat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at hb2
    linear_combination -hb2
  have hD01 : D 0 1 = 0 := by
    have h1 : bilin2 E10Mat D0Mat = 0 := by decide
    rw [h1] at hb3
    simp only [bilin2, E10Mat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at hb3
    linear_combination -hb3
  have hD00sq : D 0 0 ^ 2 = 1 := by
    have hd0 : D0Mat.det = -1 := by decide
    rw [Matrix.det_fin_two, hD11, hD10, hD01, hd0] at hDdet0
    linear_combination -hDdet0
  rcases zmod5_sq_eq_one hD00sq with hD1 | hDm1
  · have hDeq : D = D0Mat := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [D0Mat, hD11, hD1, hD01, hD10]
    apply eq_of_matAction_eq
    intro X
    rw [matAction_one]
    conv_lhs => rw [mat2_decomp X]
    rw [matAction_add, matAction_add, matAction_add,
      matAction_smul, matAction_smul, matAction_smul, matAction_smul,
      hh3_one, hh3_E01, hh3_E10, hD_def, hDeq, ← mat2_decomp X]
  · exfalso
    have hDeq : D = -D0Mat := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [D0Mat, hD11, hDm1, hD01, hD10]
    have hswap : ∀ X, matAction h3.val X = !![X 1 1, X 0 1; X 1 0, X 0 0] := by
      intro X
      conv_lhs => rw [mat2_decomp X]
      rw [matAction_add, matAction_add, matAction_add,
        matAction_smul, matAction_smul, matAction_smul, matAction_smul,
        hh3_one, hh3_E01, hh3_E10, hD_def, hDeq]
      have h6 : (6 : ZMod 5) = 1 := by decide
      ext i j; fin_cases i <;> fin_cases j <;> simp [E01Mat, E10Mat, D0Mat]
      · calc 3 * (X 0 0 + X 1 1) + -(3 * (X 0 0 - X 1 1)) = 6 * X 1 1 := by ring
          _ = X 1 1 := by rw [h6, one_mul]
      · calc 3 * (X 0 0 + X 1 1) + 3 * (X 0 0 - X 1 1) = 6 * X 0 0 := by ring
          _ = X 0 0 := by rw [h6, one_mul]
    let Jmat : Matrix (Fin 4) (Fin 4) (ZMod 5) :=
      !![0, 0, 0, 1; 0, 1, 0, 0; 0, 0, 1, 0; 1, 0, 0, 0]
    have hJJ : Jmat * Jmat = 1 := by decide
    let J : GL (Fin 4) (ZMod 5) := ⟨Jmat, Jmat, hJJ, hJJ⟩
    have hh3J : h3.val = J := by
      apply eq_of_matAction_eq
      intro X
      rw [hswap X]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [matAction, vecToMat2, mat2ToVec, J, Jmat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    have hdetJ : h3.val.val.det = 1 := h3.prop.1
    rw [hh3J] at hdetJ
    have hJdet : Jmat.det = -1 := by decide
    change Jmat.det = 1 at hdetJ
    rw [hJdet] at hdetJ
    exact absurd hdetJ (by decide)

private theorem psiRaw_surj : Function.Surjective psiRaw := by
  intro h
  let Amat : Matrix (Fin 2) (Fin 2) (ZMod 5) := matAction h.val 1
  have hAdet : Amat.det = 1 := by
    rw [det_matAction h.prop, Matrix.det_one]
  let A : SpecialLinearGroup (Fin 2) (ZMod 5) := ⟨Amat, hAdet⟩
  have hA_mem : lrUnit (sl2ToGL5 A)⁻¹ 1 ∈ SOdet5 := by
    have hd : (sl2ToGL5 A)⁻¹.val.det = 1 := by
      rw [← sl2ToGL5_inv, sl2ToGL5_val]; exact A⁻¹.prop
    refine ⟨?_, ?_⟩
    · show (lrMat (sl2ToGL5 A)⁻¹.val (1 : GL (Fin 2) (ZMod 5)).val).det = 1
      rw [lrMat_det, hd, Units.val_one, Matrix.det_one]; ring
    · show (lrMat (sl2ToGL5 A)⁻¹.val (1 : GL (Fin 2) (ZMod 5)).val)ᵀ * G2 *
          lrMat (sl2ToGL5 A)⁻¹.val (1 : GL (Fin 2) (ZMod 5)).val = G2
      rw [lrMat_orth, hd, Units.val_one, Matrix.det_one, mul_one, one_smul]
  let h1 : SOdet5 := ⟨lrUnit (sl2ToGL5 A)⁻¹ 1 * h.val, SOdet5.mul_mem hA_mem h.prop⟩
  have hh1_one : matAction h1.val 1 = 1 := by
    change matAction (lrUnit (sl2ToGL5 A)⁻¹ 1 * h.val) 1 = 1
    rw [matAction_mul, matAction_lrUnit]
    change (sl2ToGL5 A)⁻¹.val * (sl2ToGL5 A).val * 1 = 1
    rw [gl_inv_mul, Matrix.mul_one]
  obtain ⟨P1, hh2_one, hh2_E01⟩ := soDet5_step_E01 h1 hh1_one
  let h2 : SOdet5 := ⟨lrUnit P1⁻¹ P1 * h1.val, SOdet5.mul_mem (lrUnit_conj_mem_SOdet5 P1) h1.prop⟩
  obtain ⟨U, hh3_one, hh3_E01, hh3_E10⟩ := soDet5_step_E10 h2 hh2_one hh2_E01
  let h3 : SOdet5 := ⟨lrUnit U U⁻¹ * h2.val,
    SOdet5.mul_mem (by simpa [inv_inv] using lrUnit_conj_mem_SOdet5 U⁻¹) h2.prop⟩
  have hh3_eq_one : h3.val = 1 := soDet5_eq_one_of_fix_three h3 hh3_one hh3_E01 hh3_E10
  refine ⟨(A, P1 * U⁻¹), ?_⟩
  apply Subtype.ext
  change lrUnit (sl2ToGL5 A * (P1 * U⁻¹)) (P1 * U⁻¹)⁻¹ = h.val
  have hprod : lrUnit U U⁻¹ * lrUnit P1⁻¹ P1 * lrUnit (sl2ToGL5 A)⁻¹ 1 * h.val = 1 := by
    simpa only [h3, h2, h1, mul_assoc] using hh3_eq_one
  have hcomp : lrUnit U U⁻¹ * lrUnit P1⁻¹ P1 * lrUnit (sl2ToGL5 A)⁻¹ 1 =
      (lrUnit (sl2ToGL5 A * (P1 * U⁻¹)) (P1 * U⁻¹)⁻¹)⁻¹ := by
    rw [lrUnit_mul, lrUnit_mul]
    apply eq_inv_of_mul_eq_one_left
    rw [lrUnit_mul]
    simp only [_root_.mul_inv_rev, inv_inv, one_mul, mul_assoc, inv_mul_cancel_left,
      mul_inv_cancel, lrUnit_one]
  rw [hcomp] at hprod
  exact inv_mul_eq_one.1 hprod

private def scalarGL5 (c : (ZMod 5)ˣ) : GL (Fin 2) (ZMod 5) :=
  ⟨!![c.val, 0; 0, c.val], !![c⁻¹.val, 0; 0, c⁻¹.val],
    by ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

private theorem scalarGL5_comm (c : (ZMod 5)ˣ) (X : Matrix (Fin 2) (Fin 2) (ZMod 5)) :
    (scalarGL5 c).val * X = X * (scalarGL5 c).val := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [scalarGL5, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

private theorem center_GL2_zmod5 {Q : GL (Fin 2) (ZMod 5)}
    (hQ : ∀ X : Matrix (Fin 2) (Fin 2) (ZMod 5), Q.val * X = X * Q.val) :
    ∃ c : (ZMod 5)ˣ, Q = scalarGL5 c := by
  have h00 := hQ !![1, 0; 0, 0]
  have h01 := hQ !![0, 1; 0, 0]
  have hQ01 : Q.val 0 1 = 0 := by
    have := congrFun (congrFun h00 0) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this.symm
  have hQ10 : Q.val 1 0 = 0 := by
    have := congrFun (congrFun h00 1) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have hQdiag : Q.val 0 0 = Q.val 1 1 := by
    have := congrFun (congrFun h01 0) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two, hQ01, hQ10] using this
  have hc0 : Q.val 0 0 ≠ 0 := by
    intro h0
    have hdet : Q.val.det * (Q⁻¹).val.det = 1 := by
      rw [← Matrix.det_mul, gl_mul_inv, Matrix.det_one]
    rw [Matrix.det_fin_two, h0, hQ01] at hdet
    simp only [zero_mul, sub_zero] at hdet
    exact absurd hdet (by decide)
  refine ⟨⟨Q.val 0 0, inv5 (Q.val 0 0), mul_inv5 hc0, inv5_mul hc0⟩, ?_⟩
  apply Units.ext
  ext i j; fin_cases i <;> fin_cases j <;> simp [scalarGL5, hQ01, hQ10, hQdiag]

private theorem psiRaw_eq_iff (A1 A2 : SpecialLinearGroup (Fin 2) (ZMod 5))
    (P1 P2 : GL (Fin 2) (ZMod 5)) :
    psiRaw (A1, P1) = psiRaw (A2, P2) ↔ A1 = A2 ∧ ∃ c : (ZMod 5)ˣ, P1 = P2 * scalarGL5 c := by
  constructor
  · intro h
    have hact : ∀ X, A1.val * P1.val * X * P1⁻¹.val = A2.val * P2.val * X * P2⁻¹.val := fun X => by
      have hv : (psiRaw (A1, P1)).val = (psiRaw (A2, P2)).val := congrArg Subtype.val h
      have hm := congrArg (fun g => matAction g X) hv
      simpa only [psiRaw, matAction_lrUnit, Units.val_mul, sl2ToGL5_val] using hm
    have hA : A1 = A2 := by
      apply Subtype.ext
      have h1 := hact 1
      simp only [Matrix.mul_one, Matrix.mul_assoc, gl_mul_inv] at h1
      exact h1
    subst hA
    have hcomm : ∀ X, (P2⁻¹ * P1).val * X = X * (P2⁻¹ * P1).val := by
      intro X
      have hX := hact X
      have hX2 : P1.val * X * P1⁻¹.val = P2.val * X * P2⁻¹.val := by
        have hmul := congrArg (fun M => (sl2ToGL5 A1)⁻¹.val * M) hX
        change (sl2ToGL5 A1)⁻¹.val * ((sl2ToGL5 A1).val * P1.val * X * P1⁻¹.val) =
          (sl2ToGL5 A1)⁻¹.val * ((sl2ToGL5 A1).val * P2.val * X * P2⁻¹.val) at hmul
        simpa only [← Matrix.mul_assoc, gl_inv_mul, Matrix.one_mul] using hmul
      calc (P2⁻¹ * P1).val * X
          = P2⁻¹.val * (P1.val * X * P1⁻¹.val) * P1.val := by
            simp only [Units.val_mul, Matrix.mul_assoc]
            rw [gl_inv_mul, Matrix.mul_one]
        _ = P2⁻¹.val * (P2.val * X * P2⁻¹.val) * P1.val := by rw [hX2]
        _ = X * (P2⁻¹ * P1).val := by
            simp only [Units.val_mul, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc P2⁻¹.val, gl_inv_mul, Matrix.one_mul]
    obtain ⟨c, hc⟩ := center_GL2_zmod5 hcomm
    refine ⟨rfl, c, ?_⟩
    calc P1 = P2 * (P2⁻¹ * P1) := by simp
      _ = P2 * scalarGL5 c := by rw [hc]
  · rintro ⟨rfl, c, rfl⟩
    apply Subtype.ext
    apply eq_of_matAction_eq
    intro X
    simp only [psiRaw, matAction_lrUnit, Units.val_mul, sl2ToGL5_val, _root_.mul_inv_rev]
    calc A1.val * (P2.val * (scalarGL5 c).val) * X * ((scalarGL5 c)⁻¹.val * P2⁻¹.val)
        = A1.val * P2.val * ((scalarGL5 c).val * X) * (scalarGL5 c)⁻¹.val * P2⁻¹.val := by
          simp only [Matrix.mul_assoc]
      _ = A1.val * P2.val * (X * (scalarGL5 c).val) * (scalarGL5 c)⁻¹.val * P2⁻¹.val := by
          rw [scalarGL5_comm]
      _ = A1.val * P2.val * X * ((scalarGL5 c).val * (scalarGL5 c)⁻¹.val) * P2⁻¹.val := by
          simp only [Matrix.mul_assoc]
      _ = A1.val * P2.val * X * P2⁻¹.val := by rw [gl_mul_inv, Matrix.mul_one]

private theorem card_SOFMod_zmod5 : Nat.card (SOFMod (ZMod 5)) = 14400 := by
  obtain ⟨eSO⟩ := SOFMod5_equiv_SOdet5
  rw [Nat.card_congr eSO]
  have hfib : ∀ h : SOdet5, Nonempty ({x // psiRaw x = h} ≃ (ZMod 5)ˣ) := by
    intro h
    obtain ⟨⟨A0, P0⟩, h0⟩ := psiRaw_surj h
    have hinj : Function.Injective (fun c : (ZMod 5)ˣ => P0 * scalarGL5 c) := by
      intro c1 c2 hc
      have hsc : scalarGL5 c1 = scalarGL5 c2 := mul_left_cancel hc
      have h00 := congrArg (fun M : GL (Fin 2) (ZMod 5) => M.val 0 0) hsc
      exact Units.ext h00
    let f : (ZMod 5)ˣ → {x // psiRaw x = h} := fun c =>
      ⟨(A0, P0 * scalarGL5 c), by
        rw [← h0, psiRaw_eq_iff]
        exact ⟨rfl, c, rfl⟩⟩
    have hbij : Function.Bijective f := by
      constructor
      · intro c1 c2 hc
        have hP : P0 * scalarGL5 c1 = P0 * scalarGL5 c2 :=
          congrArg (fun y : {x // psiRaw x = h} => y.val.2) hc
        exact hinj hP
      · rintro ⟨⟨A1, P1⟩, h1⟩
        rw [← h0, psiRaw_eq_iff] at h1
        obtain ⟨rfl, c, rfl⟩ := h1
        exact ⟨c, rfl⟩
    exact ⟨(Equiv.ofBijective f hbij).symm⟩
  let efib : (h : SOdet5) → {x // psiRaw x = h} ≃ (ZMod 5)ˣ := fun h => Classical.choice (hfib h)
  let eTot : (SpecialLinearGroup (Fin 2) (ZMod 5) × GL (Fin 2) (ZMod 5)) ≃
      (SOdet5 × (ZMod 5)ˣ) :=
    (Equiv.sigmaFiberEquiv psiRaw).symm.trans
      ((Equiv.sigmaCongrRight efib).trans (Equiv.sigmaEquivProd SOdet5 (ZMod 5)ˣ))
  have hcard := Nat.card_congr eTot
  rw [Nat.card_prod, Nat.card_prod, card_SL2_zmod5, card_GL2_zmod5, card_units_zmod5] at hcard
  omega

private def phi5 :
    SpecialLinearGroup (Fin 2) (ZMod 5) × SpecialLinearGroup (Fin 2) (ZMod 5) →*
      GL (Fin 4) (ZMod 5) where
  toFun x := P5Unit⁻¹ * lrUnit (sl2ToGL5 x.1) (sl2ToGL5 x.2)⁻¹ * P5Unit
  map_one' := by
    change P5Unit⁻¹ * lrUnit (sl2ToGL5 1) (sl2ToGL5 1)⁻¹ * P5Unit = 1
    rw [sl2ToGL5_one, inv_one, lrUnit_one, mul_one, inv_mul_cancel]
  map_mul' x y := by
    change P5Unit⁻¹ * lrUnit (sl2ToGL5 (x.1 * y.1)) (sl2ToGL5 (x.2 * y.2))⁻¹ * P5Unit =
      (P5Unit⁻¹ * lrUnit (sl2ToGL5 x.1) (sl2ToGL5 x.2)⁻¹ * P5Unit) *
      (P5Unit⁻¹ * lrUnit (sl2ToGL5 y.1) (sl2ToGL5 y.2)⁻¹ * P5Unit)
    rw [sl2ToGL5_mul, sl2ToGL5_mul, _root_.mul_inv_rev, ← lrUnit_mul]
    simp only [mul_assoc, mul_inv_cancel_left]

private theorem card_ker_phi5 : Nat.card phi5.ker = 2 := by
  have hmem : ∀ x, x ∈ phi5.ker ↔ x = (1, 1) ∨ x = (-1, -1) := by
    intro ⟨L, R⟩
    rw [MonoidHom.mem_ker]
    constructor
    · intro h
      have hlr : lrUnit (sl2ToGL5 L) (sl2ToGL5 R)⁻¹ = 1 := by
        have h1 : P5Unit⁻¹ * lrUnit (sl2ToGL5 L) (sl2ToGL5 R)⁻¹ * P5Unit = 1 := h
        calc lrUnit (sl2ToGL5 L) (sl2ToGL5 R)⁻¹
            = P5Unit * (P5Unit⁻¹ * lrUnit (sl2ToGL5 L) (sl2ToGL5 R)⁻¹ * P5Unit) * P5Unit⁻¹ := by
              simp [mul_assoc]
          _ = 1 := by rw [h1, mul_one, mul_inv_cancel]
      have hact : ∀ X, L.val * X * (R⁻¹).val = X := fun X => by
        have hm := congrArg (fun g => matAction g X) hlr
        simpa only [matAction_lrUnit, matAction_one, ← sl2ToGL5_inv, sl2ToGL5_val] using hm
      have hLR : L = R := by
        apply Subtype.ext
        have h1 := hact 1
        rw [Matrix.mul_one] at h1
        have h2 := congrArg (fun M => M * R.val) h1
        rw [Matrix.mul_assoc, show (R⁻¹).val * R.val = 1 from (sl2ToGL5 R).inv_val,
          Matrix.mul_one, Matrix.one_mul] at h2
        exact h2
      subst hLR
      have hcomm : ∀ X, (sl2ToGL5 L).val * X = X * (sl2ToGL5 L).val := fun X => by
        have hX := hact X
        have h2 := congrArg (fun M => M * L.val) hX
        rw [Matrix.mul_assoc, show (L⁻¹).val * L.val = 1 from (sl2ToGL5 L).inv_val,
          Matrix.mul_one] at h2
        exact h2
      obtain ⟨c, hc⟩ := center_GL2_zmod5 hcomm
      have hLval : L.val = !![c.val, 0; 0, c.val] := congrArg Units.val hc
      have hcsq : c.val ^ 2 = 1 := by
        have hd := L.prop
        rw [hLval, Matrix.det_fin_two_of] at hd
        linear_combination hd
      rcases zmod5_sq_eq_one hcsq with hc1 | hcm1
      · left
        have hL1 : L = 1 := by
          apply Subtype.ext; rw [hLval, hc1]
          ext i j; fin_cases i <;> fin_cases j <;> simp
        exact Prod.ext hL1 hL1
      · right
        have hLm1 : L = -1 := by
          apply Subtype.ext; rw [hLval, hcm1]
          ext i j; fin_cases i <;> fin_cases j <;> simp
        exact Prod.ext hLm1 hLm1
    · rintro (h | h)
      · rw [h]; exact map_one phi5
      · rw [h]
        apply Units.ext
        have hm : lrUnit (sl2ToGL5 (-1)) (sl2ToGL5 (-1))⁻¹ = 1 := by
          apply eq_of_matAction_eq
          intro X
          rw [matAction_lrUnit, matAction_one, ← sl2ToGL5_inv, sl2ToGL5_val, sl2ToGL5_val]
          have hinv : ((-1 : SpecialLinearGroup (Fin 2) (ZMod 5))⁻¹).val = -1 := by
            rw [sl2_inv_val5]
            ext i j; fin_cases i <;> fin_cases j <;> simp
          rw [hinv]
          change (-1 : Matrix (Fin 2) (Fin 2) (ZMod 5)) * X * (-1) = X
          simp
        change (P5Unit⁻¹ * lrUnit (sl2ToGL5 (-1)) (sl2ToGL5 (-1))⁻¹ * P5Unit).val =
          (1 : GL (Fin 4) (ZMod 5)).val
        rw [hm, mul_one, inv_mul_cancel]
  let e : Bool ≃ phi5.ker :=
    { toFun := fun b =>
        if b then ⟨(1, 1), (hmem _).2 (Or.inl rfl)⟩
        else ⟨(-1, -1), (hmem _).2 (Or.inr rfl)⟩
      invFun := fun x => decide (x.val = (1, 1))
      left_inv := fun b => by
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not]
          intro h
          have h00 := congrFun (congrFun (congrArg (fun p :
            SpecialLinearGroup (Fin 2) (ZMod 5) × SpecialLinearGroup (Fin 2) (ZMod 5) => p.1.val) h) 0) 0
          revert h00; decide
        · simp
      right_inv := fun ⟨x, hx⟩ => by
        rcases (hmem x).1 hx with rfl | rfl
        · simp
        · have hne : ((-1 : SpecialLinearGroup (Fin 2) (ZMod 5)), (-1 : SpecialLinearGroup (Fin 2) (ZMod 5))) ≠ (1, 1) := by
            intro h
            have h00 := congrFun (congrFun (congrArg (fun p :
              SpecialLinearGroup (Fin 2) (ZMod 5) × SpecialLinearGroup (Fin 2) (ZMod 5) => p.1.val) h) 0) 0
            revert h00; decide
          simp [hne] }
  rw [← Nat.card_congr e]
  simp

private theorem card_range_phi5 : Nat.card phi5.range = 7200 := by
  have h1 : Nat.card (SpecialLinearGroup (Fin 2) (ZMod 5) ×
      SpecialLinearGroup (Fin 2) (ZMod 5)) = 14400 := by
    rw [Nat.card_prod, card_SL2_zmod5]
  have hlag := Subgroup.card_mul_index phi5.ker
  rw [Subgroup.index_eq_card, card_ker_phi5, h1] at hlag
  have heq := Nat.card_congr (QuotientGroup.quotientKerEquivRange phi5).toEquiv
  rw [heq] at hlag
  omega

private def E12SL5 : SpecialLinearGroup (Fin 2) (ZMod 5) := ⟨!![1, 1; 0, 1], by decide⟩
private def E21SL5 : SpecialLinearGroup (Fin 2) (ZMod 5) := ⟨!![1, 0; 1, 1], by decide⟩

private def E12Of (t : ZMod 5) : SpecialLinearGroup (Fin 2) (ZMod 5) :=
  ⟨!![1, t; 0, 1], by simp [Matrix.det_fin_two_of]⟩

private def E21Of (t : ZMod 5) : SpecialLinearGroup (Fin 2) (ZMod 5) :=
  ⟨!![1, 0; t, 1], by simp [Matrix.det_fin_two_of]⟩

private theorem E12Of_mem_closure (t : ZMod 5) :
    E12Of t ∈ Subgroup.closure ({E12SL5, E21SL5} : Set (SpecialLinearGroup (Fin 2) (ZMod 5))) := by
  have h1 : E12SL5 ∈ Subgroup.closure ({E12SL5, E21SL5} : Set _) :=
    Subgroup.subset_closure (by simp)
  have hpow : ∀ n : ℕ, (E12SL5 ^ n).val = !![1, (n : ZMod 5); 0, 1] := by
    intro n
    induction n with
    | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
    | succ n ih =>
      rw [pow_succ, SpecialLinearGroup.coe_mul, ih]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [E12SL5, Matrix.mul_apply, Fin.sum_univ_two]
      ring
  have hteq : E12Of t = E12SL5 ^ t.val := by
    apply Subtype.ext
    rw [hpow t.val]
    simp [E12Of]
  rw [hteq]
  exact Subgroup.pow_mem _ h1 t.val

private theorem E21Of_mem_closure (t : ZMod 5) :
    E21Of t ∈ Subgroup.closure ({E12SL5, E21SL5} : Set (SpecialLinearGroup (Fin 2) (ZMod 5))) := by
  have h1 : E21SL5 ∈ Subgroup.closure ({E12SL5, E21SL5} : Set _) :=
    Subgroup.subset_closure (by simp)
  have hpow : ∀ n : ℕ, (E21SL5 ^ n).val = !![1, 0; (n : ZMod 5), 1] := by
    intro n
    induction n with
    | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
    | succ n ih =>
      rw [pow_succ, SpecialLinearGroup.coe_mul, ih]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [E21SL5, Matrix.mul_apply, Fin.sum_univ_two]
  have hteq : E21Of t = E21SL5 ^ t.val := by
    apply Subtype.ext
    rw [hpow t.val]
    simp [E21Of]
  rw [hteq]
  exact Subgroup.pow_mem _ h1 t.val

private theorem sl2_zmod5_eq_closure :
    Subgroup.closure ({E12SL5, E21SL5} : Set (SpecialLinearGroup (Fin 2) (ZMod 5))) = ⊤ := by
  set K := Subgroup.closure ({E12SL5, E21SL5} : Set (SpecialLinearGroup (Fin 2) (ZMod 5)))
  have mem_of_c_ne_zero : ∀ M : SpecialLinearGroup (Fin 2) (ZMod 5), M.val 1 0 ≠ 0 → M ∈ K := by
    intro M hc
    have hdet : M.val 0 0 * M.val 1 1 - M.val 0 1 * M.val 1 0 = 1 := by
      have := M.prop; rwa [Matrix.det_fin_two] at this
    let c := M.val 1 0
    let x := (M.val 0 0 - 1) * inv5 c
    let y := (M.val 1 1 - 1) * inv5 c
    have hfac : M = E12Of x * E21Of c * E12Of y := by
      apply Subtype.ext
      rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [E12Of, E21Of, Matrix.mul_apply, Fin.sum_univ_two]
      · calc M.val 0 0 = 1 + (M.val 0 0 - 1) * (inv5 c * c) := by rw [inv5_mul hc]; ring
          _ = 1 + x * c := by simp only [x]; ring
      · have hxc : 1 + x * c = M.val 0 0 := by
          calc 1 + x * c = 1 + (M.val 0 0 - 1) * (inv5 c * c) := by simp only [x]; ring
            _ = M.val 0 0 := by rw [inv5_mul hc]; ring
        have hbc : M.val 0 1 * c = M.val 0 0 * M.val 1 1 - 1 := by
          simp only [c]; linear_combination -hdet
        calc M.val 0 1 = M.val 0 1 * (c * inv5 c) := by rw [mul_inv5 hc, mul_one]
          _ = (M.val 0 1 * c) * inv5 c := by ring
          _ = (M.val 0 0 * M.val 1 1 - 1) * inv5 c := by rw [hbc]
          _ = (M.val 0 0 * (M.val 1 1 - 1) + (M.val 0 0 - 1)) * inv5 c := by ring
          _ = M.val 0 0 * y + x := by simp only [x, y]; ring
          _ = (1 + x * c) * y + x := by rw [hxc]
      · rfl
      · calc M.val 1 1 = 1 + (M.val 1 1 - 1) * (c * inv5 c) := by rw [mul_inv5 hc]; ring
          _ = c * y + 1 := by simp only [y]; ring
    rw [hfac]
    exact K.mul_mem (K.mul_mem (E12Of_mem_closure x) (E21Of_mem_closure c)) (E12Of_mem_closure y)
  have hW_mem : E12Of 1 * E21Of (-1) * E12Of 1 ∈ K :=
    K.mul_mem (K.mul_mem (E12Of_mem_closure 1) (E21Of_mem_closure (-1))) (E12Of_mem_closure 1)
  have hW_val : (E12Of 1 * E21Of (-1) * E12Of 1).val = !![0, 1; -1, 0] := by
    rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [E12Of, E21Of, Matrix.mul_apply, Fin.sum_univ_two]
  rw [eq_top_iff]
  intro M _
  by_cases hc : M.val 1 0 ≠ 0
  · exact mem_of_c_ne_zero M hc
  · have hc0 : M.val 1 0 = 0 := not_not.1 hc
    have ha0 : M.val 0 0 ≠ 0 := by
      intro ha
      have hdet := M.prop
      rw [Matrix.det_fin_two, ha, hc0] at hdet
      simp only [zero_mul, mul_zero, sub_zero] at hdet
      exact absurd hdet (by decide)
    let W := E12Of 1 * E21Of (-1) * E12Of 1
    have hWM_c : (W * M).val 1 0 ≠ 0 := by
      have hv : (W * M).val 1 0 = -M.val 0 0 := by
        simp [SpecialLinearGroup.coe_mul, W, hW_val, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hv]
      exact neg_ne_zero.2 ha0
    have hWM : W * M ∈ K := mem_of_c_ne_zero (W * M) hWM_c
    have hM : M = W⁻¹ * (W * M) := by simp
    rw [hM]
    exact K.mul_mem (K.inv_mem hW_mem) hWM

private def g1_5 : SpecialLinearGroup (Fin 2) (ZMod 5) × SpecialLinearGroup (Fin 2) (ZMod 5) :=
  (⟨!![1, 2; 3, 2], by decide⟩, ⟨!![2, 3; 2, 1], by decide⟩)

private def g2_5 : SpecialLinearGroup (Fin 2) (ZMod 5) × SpecialLinearGroup (Fin 2) (ZMod 5) :=
  (⟨!![2, 3; 3, 0], by decide⟩, ⟨!![0, 2; 2, 2], by decide⟩)

private def g3_5 : SpecialLinearGroup (Fin 2) (ZMod 5) × SpecialLinearGroup (Fin 2) (ZMod 5) :=
  (⟨!![1, 0; 2, 1], by decide⟩, ⟨!![1, 3; 0, 1], by decide⟩)

private theorem phi5_g1 : phi5 g1_5 = reduceMod 5 ⟨S1Unit * S2Unit, S1_mul_S2_mem_Gamma⟩ := by
  apply Units.ext
  change P5InvMat * lrMat g1_5.1.val (g1_5.2⁻¹).val * P5Mat =
    (Int.castRingHom (ZMod 5)).mapMatrix (S1 * S2)
  rw [sl2_inv_val5]
  decide

private theorem phi5_g2 : phi5 g2_5 = reduceMod 5 ⟨S2Unit * S3Unit, S2_mul_S3_mem_Gamma⟩ := by
  apply Units.ext
  change P5InvMat * lrMat g2_5.1.val (g2_5.2⁻¹).val * P5Mat =
    (Int.castRingHom (ZMod 5)).mapMatrix (S2 * S3)
  rw [sl2_inv_val5]
  decide

private theorem phi5_g3 : phi5 g3_5 = reduceMod 5 ⟨S3Unit * S4Unit, S3_mul_S4_mem_Gamma⟩ := by
  apply Units.ext
  change P5InvMat * lrMat g3_5.1.val (g3_5.2⁻¹).val * P5Mat =
    (Int.castRingHom (ZMod 5)).mapMatrix (S3 * S4)
  rw [sl2_inv_val5]
  decide

private theorem range_reduceMod5_eq_phi5 : (reduceMod 5).range = phi5.range := by
  apply le_antisymm
  · rintro _ ⟨γ, rfl⟩
    let r5 : GL (Fin 4) ℤ →* GL (Fin 4) (ZMod 5) :=
      Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod 5))
    have hγ : γ.val ∈ Subgroup.closure ({S1Unit * S2Unit, S2Unit * S3Unit, S3Unit * S4Unit} :
        Set (GL (Fin 4) ℤ)) := by
      rw [← Gamma_eq_closure]; exact γ.prop
    change r5 γ.val ∈ phi5.range
    refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hγ
    · intro y hy
      rcases hy with rfl | rfl | rfl
      · exact ⟨g1_5, phi5_g1⟩
      · exact ⟨g2_5, phi5_g2⟩
      · exact ⟨g3_5, phi5_g3⟩
    · rw [map_one]; exact phi5.range.one_mem
    · intro x y _ _ hx hy; rw [map_mul]; exact phi5.range.mul_mem hx hy
    · intro x _ hx; rw [map_inv]; exact phi5.range.inv_mem hx
  · set H : Subgroup (SpecialLinearGroup (Fin 2) (ZMod 5) × SpecialLinearGroup (Fin 2) (ZMod 5)) :=
      Subgroup.closure {g1_5, g2_5, g3_5}
    have hg1H : g1_5 ∈ H := Subgroup.subset_closure (by simp)
    have hg2H : g2_5 ∈ H := Subgroup.subset_closure (by simp)
    have hg3H : g3_5 ∈ H := Subgroup.subset_closure (by simp)
    have hE12_L : (E12SL5, (1 : SpecialLinearGroup (Fin 2) (ZMod 5))) ∈ H := by
      have hw : (g3_5 * g1_5) ^ 3 = (E12SL5, 1) := by
        apply Prod.ext <;> apply Subtype.ext
        · change (g3_5.1.val * g1_5.1.val) ^ 3 = E12SL5.val; decide
        · change (g3_5.2.val * g1_5.2.val) ^ 3 = (1 : Matrix (Fin 2) (Fin 2) (ZMod 5)); decide
      rw [← hw]
      exact H.pow_mem (H.mul_mem hg3H hg1H) 3
    have hE21_L : (E21SL5, (1 : SpecialLinearGroup (Fin 2) (ZMod 5))) ∈ H := by
      have hw : g2_5⁻¹ * (E12SL5, 1) * g2_5 = (E21SL5, 1) := by
        apply Prod.ext <;> apply Subtype.ext
        · change (g2_5.1⁻¹).val * E12SL5.val * g2_5.1.val = E21SL5.val
          rw [sl2_inv_val5]; decide
        · change (g2_5.2⁻¹).val * 1 * g2_5.2.val = (1 : Matrix (Fin 2) (Fin 2) (ZMod 5))
          rw [sl2_inv_val5]; decide
      rw [← hw]
      exact H.mul_mem (H.mul_mem (H.inv_mem hg2H) hE12_L) hg2H
    have hE21_R : ((1 : SpecialLinearGroup (Fin 2) (ZMod 5)), E21SL5) ∈ H := by
      have hw : (g3_5⁻¹ * g1_5) ^ 3 = (1, E21SL5) := by
        apply Prod.ext <;> apply Subtype.ext
        · change ((g3_5.1⁻¹).val * g1_5.1.val) ^ 3 = (1 : Matrix (Fin 2) (Fin 2) (ZMod 5))
          rw [sl2_inv_val5]; decide
        · change ((g3_5.2⁻¹).val * g1_5.2.val) ^ 3 = E21SL5.val
          rw [sl2_inv_val5]; decide
      rw [← hw]
      exact H.pow_mem (H.mul_mem (H.inv_mem hg3H) hg1H) 3
    have hE12_R : ((1 : SpecialLinearGroup (Fin 2) (ZMod 5)), E12SL5) ∈ H := by
      have hw : g2_5⁻¹ * (1, E21SL5) * g2_5 = (1, E12SL5) := by
        apply Prod.ext <;> apply Subtype.ext
        · change (g2_5.1⁻¹).val * 1 * g2_5.1.val = (1 : Matrix (Fin 2) (Fin 2) (ZMod 5))
          rw [sl2_inv_val5]; decide
        · change (g2_5.2⁻¹).val * E21SL5.val * g2_5.2.val = E12SL5.val
          rw [sl2_inv_val5]; decide
      rw [← hw]
      exact H.mul_mem (H.mul_mem (H.inv_mem hg2H) hE21_R) hg2H
    have hL : ∀ L : SpecialLinearGroup (Fin 2) (ZMod 5), (L, (1 : SpecialLinearGroup (Fin 2) (ZMod 5))) ∈ H := by
      intro L
      have hmem : L ∈ Subgroup.closure ({E12SL5, E21SL5} : Set _) := by
        rw [sl2_zmod5_eq_closure]; trivial
      refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hmem
      · intro x hx; rcases hx with rfl | rfl; exact hE12_L; exact hE21_L
      · exact H.one_mem
      · intro x y _ _ hx hy
        simpa [Prod.mk_mul_mk] using H.mul_mem hx hy
      · intro x _ hx
        simpa [Prod.inv_mk] using H.inv_mem hx
    have hR : ∀ R : SpecialLinearGroup (Fin 2) (ZMod 5), ((1 : SpecialLinearGroup (Fin 2) (ZMod 5)), R) ∈ H := by
      intro R
      have hmem : R ∈ Subgroup.closure ({E12SL5, E21SL5} : Set _) := by
        rw [sl2_zmod5_eq_closure]; trivial
      refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hmem
      · intro x hx; rcases hx with rfl | rfl; exact hE12_R; exact hE21_R
      · exact H.one_mem
      · intro x y _ _ hx hy
        simpa [Prod.mk_mul_mk] using H.mul_mem hx hy
      · intro x _ hx
        simpa [Prod.inv_mk] using H.inv_mem hx
    have hH_top : H = ⊤ := by
      rw [eq_top_iff]
      rintro ⟨L, R⟩ _
      have hprod : (L, R) = (L, 1) * (1, R) := by simp
      rw [hprod]
      exact H.mul_mem (hL L) (hR R)
    have hH_le : H ≤ (reduceMod 5).range.comap phi5 := by
      rw [Subgroup.closure_le]
      intro x hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨⟨S1Unit * S2Unit, S1_mul_S2_mem_Gamma⟩, phi5_g1.symm⟩
      · exact ⟨⟨S2Unit * S3Unit, S2_mul_S3_mem_Gamma⟩, phi5_g2.symm⟩
      · exact ⟨⟨S3Unit * S4Unit, S3_mul_S4_mem_Gamma⟩, phi5_g3.symm⟩
    rintro _ ⟨x, rfl⟩
    have hxH : x ∈ H := by rw [hH_top]; trivial
    exact hH_le hxH

private theorem card_Gamma_quot_5 : Nat.card (Gamma ⧸ GammaCong 5) = 7200 := by
  have heq : (Gamma ⧸ GammaCong 5) ≃* (reduceMod 5).range :=
    (QuotientGroup.quotientMulEquivOfEq (ker_reduceMod 5).symm).trans
      (QuotientGroup.quotientKerEquivRange (reduceMod 5))
  rw [Nat.card_congr heq.toEquiv, range_reduceMod5_eq_phi5, card_range_phi5]

end FiveTestHelpers

/-- Concrete cardinality witness refuting `Printed.lemma_2_3_2` at $q = 5$ (`E-205`). -/
theorem Printed.five_test :
    Nat.Coprime 5 6 ∧ Nat.card (Gamma ⧸ GammaCong 5) = 7200 ∧
    Nat.card (SOFMod (ZMod 5)) = 14400 :=
  ⟨by decide, card_Gamma_quot_5, card_SOFMod_zmod5⟩

/-- False as printed at $q = 5$ (and $q = 7$): $|\Gamma/\Gamma(5)| = 7200$
whereas $|\mathrm{SO}_F(\mathbb{Z}/5)| = 14400$ (at primes $p \ge 5$, the image of $\Gamma$ is
the index-2 spinor-norm kernel; for products of $r$ distinct primes $\ge 5$ the index is $2^r$
by CRT). Errata entry `E-205`. -/
theorem Printed.lemma_2_3_2_false : ¬ Printed.lemma_2_3_2 := by
  intro H
  obtain ⟨hcop, hG, hSO⟩ := Printed.five_test
  obtain ⟨e⟩ := H 5 hcop
  have hcard := Nat.card_congr e.toEquiv
  omega

end Apollonian.Sec2
