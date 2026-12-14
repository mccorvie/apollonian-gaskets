module

public import Apollonian.Sec2a
import Apollonian.Sec2_Imports

/-!
# Section 2.2 (second half) and 2.3 (first half)

Bourgain–Kontorovich, *On the local-global conjecture for integral Apollonian gaskets*:
§2.2, pp. 8–9 — the subgroup $\Xi = \langle C_1, C_2 \rangle$ (2.8), the elements $\xi_{x,y}$
(2.9)–(2.10), Lemma 2.1 (2.11)–(2.16); §2.3, pp. 9–10 — finite/infinite index of $\Gamma(q)$
(2.17), the modified form $\tilde F$ and the map $\iota_0$.
-/

public section

namespace Apollonian.Sec2

open Matrix

section

private theorem mem_Gamma2_iff (g : SpecialLinearGroup (Fin 2) ℤ) :
    g ∈ CongruenceSubgroup.Gamma 2 ↔
      g 0 0 % 2 = 1 ∧ g 0 1 % 2 = 0 ∧ g 1 0 % 2 = 0 ∧ g 1 1 % 2 = 1 := by
  have h1 : ∀ x : ℤ, ((x : ZMod 2) = 1 ↔ x % 2 = 1) := by
    intro x
    rw [← Int.cast_one, ZMod.intCast_eq_intCast_iff']
    norm_num
  have h0 : ∀ x : ℤ, ((x : ZMod 2) = 0 ↔ x % 2 = 0) := by
    intro x
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; omega
  rw [CongruenceSubgroup.Gamma_mem, h1, h0, h0, h1]

private theorem SL2_mul_apply (A g : SpecialLinearGroup (Fin 2) ℤ) (i j : Fin 2) :
    (A * g) i j = A i 0 * g 0 j + A i 1 * g 1 j := by
  simp [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

private theorem SL2_det (g : SpecialLinearGroup (Fin 2) ℤ) :
    g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  have := g.2
  rw [Matrix.det_fin_two] at this
  exact this

private theorem T1_inv_apply (i j : Fin 2) :
    (T1⁻¹ : SpecialLinearGroup (Fin 2) ℤ) i j = !![1, -2; 0, 1] i j := by
  rw [SpecialLinearGroup.coe_inv, adjugate_fin_two]
  fin_cases i <;> fin_cases j <;> rfl

private theorem T2_inv_apply (i j : Fin 2) :
    (T2⁻¹ : SpecialLinearGroup (Fin 2) ℤ) i j = !![1, 0; -2, 1] i j := by
  rw [SpecialLinearGroup.coe_inv, adjugate_fin_two]
  fin_cases i <;> fin_cases j <;> rfl

private theorem T1_apply (i j : Fin 2) :
    (T1 : SpecialLinearGroup (Fin 2) ℤ) i j = !![1, 2; 0, 1] i j := rfl

private theorem T2_apply (i j : Fin 2) :
    (T2 : SpecialLinearGroup (Fin 2) ℤ) i j = !![1, 0; 2, 1] i j := rfl

private theorem T1_mem : T1 ∈ Subgroup.closure {T1, T2, -1} := Subgroup.subset_closure (by simp)
private theorem T2_mem : T2 ∈ Subgroup.closure {T1, T2, -1} := Subgroup.subset_closure (by simp)
private theorem neg_one_mem : -1 ∈ Subgroup.closure {T1, T2, -1} := Subgroup.subset_closure (by simp)

private theorem T1_mem_Gamma2 : T1 ∈ CongruenceSubgroup.Gamma 2 := by
  rw [mem_Gamma2_iff]; simp [T1_apply]
private theorem T2_mem_Gamma2 : T2 ∈ CongruenceSubgroup.Gamma 2 := by
  rw [mem_Gamma2_iff]; simp [T2_apply]

private theorem mem_of_mul_mem {A g : SpecialLinearGroup (Fin 2) ℤ} (hA : A ∈ Subgroup.closure {T1, T2, -1})
    (h : A * g ∈ Subgroup.closure {T1, T2, -1}) : g ∈ Subgroup.closure {T1, T2, -1} := by
  have := mul_mem (inv_mem hA) h
  rwa [inv_mul_cancel_left] at this

/-- Descent on `|b|` when `c = 0`. -/
private theorem mem_clos_of_c_eq_zero :
    ∀ n : ℕ, ∀ g : SpecialLinearGroup (Fin 2) ℤ, g ∈ CongruenceSubgroup.Gamma 2 →
      g 1 0 = 0 → (g 0 1).natAbs = n → g ∈ Subgroup.closure {T1, T2, -1} := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro g hg hc hn
  have hdet := SL2_det g
  rw [hc, mul_zero, sub_zero] at hdet
  have hp := (mem_Gamma2_iff g).1 hg
  have hd : g 1 1 = 1 ∨ g 1 1 = -1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hdet with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]
  by_cases hb : g 0 1 = 0
  · rcases Int.eq_one_or_neg_one_of_mul_eq_one' hdet with ⟨ha, hd⟩ | ⟨ha, hd⟩
    · have : g = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hd, hb, hc]
      rw [this]; exact Subgroup.one_mem _
    · have : g = -1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hd, hb, hc]
      rw [this]; exact neg_one_mem
  · by_cases hs : (g 0 1 + 2 * g 1 1).natAbs < n
    · refine mem_of_mul_mem T1_mem (ih _ ?_ (T1 * g) (mul_mem T1_mem_Gamma2 hg) ?_ rfl)
      · rw [SL2_mul_apply]; simpa [T1_apply] using hs
      · rw [SL2_mul_apply]; simp [T1_apply, hc]
    · refine mem_of_mul_mem (inv_mem T1_mem) (ih _ ?_ (T1⁻¹ * g)
        (mul_mem (inv_mem T1_mem_Gamma2) hg) ?_ rfl)
      · rw [SL2_mul_apply]; simp [T1_inv_apply]; omega
      · rw [SL2_mul_apply]; simp [T1_inv_apply, hc]

/-- Descent on `|a| + |c|`. -/
private theorem mem_clos_aux :
    ∀ n : ℕ, ∀ g : SpecialLinearGroup (Fin 2) ℤ, g ∈ CongruenceSubgroup.Gamma 2 →
      (g 0 0).natAbs + (g 1 0).natAbs = n → g ∈ Subgroup.closure {T1, T2, -1} := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro g hg hn
  have hp := (mem_Gamma2_iff g).1 hg
  by_cases hc : g 1 0 = 0
  · exact mem_clos_of_c_eq_zero _ g hg hc rfl
  by_cases hac : (g 1 0).natAbs < (g 0 0).natAbs
  · by_cases hs : (g 0 0 + 2 * g 1 0).natAbs < (g 0 0).natAbs
    · refine mem_of_mul_mem T1_mem (ih _ ?_ (T1 * g) (mul_mem T1_mem_Gamma2 hg) rfl)
      rw [SL2_mul_apply, SL2_mul_apply]; simp [T1_apply]; omega
    · refine mem_of_mul_mem (inv_mem T1_mem) (ih _ ?_ (T1⁻¹ * g)
        (mul_mem (inv_mem T1_mem_Gamma2) hg) rfl)
      rw [SL2_mul_apply, SL2_mul_apply]; simp [T1_inv_apply]; omega
  · by_cases hs : (g 1 0 + 2 * g 0 0).natAbs < (g 1 0).natAbs
    · refine mem_of_mul_mem T2_mem (ih _ ?_ (T2 * g) (mul_mem T2_mem_Gamma2 hg) rfl)
      rw [SL2_mul_apply, SL2_mul_apply]; simp [T2_apply]; omega
    · refine mem_of_mul_mem (inv_mem T2_mem) (ih _ ?_ (T2⁻¹ * g)
        (mul_mem (inv_mem T2_mem_Gamma2) hg) rfl)
      rw [SL2_mul_apply, SL2_mul_apply]; simp [T2_inv_apply]; omega

end

/-- Paper: §2.2, p. 8. "$T_1$ and $T_2$ generate $\Lambda(2)$, the principal 2-congruence subgroup
of $\mathrm{PSL}(2, \mathbb{Z})$."
Convention: we work in $\mathrm{SL}_2(\mathbb{Z})$ with Mathlib's `CongruenceSubgroup.Gamma 2`,
whose image in $\mathrm{PSL}_2(\mathbb{Z})$ is $\Lambda(2)$; accordingly $-I$ is added to the
generators. Since $\rho(-g) = \rho(g)$, nothing downstream changes. -/
theorem Gamma2_eq_closure :
    CongruenceSubgroup.Gamma 2 = Subgroup.closure {T1, T2, -1} := by
  apply le_antisymm
  · intro g hg
    exact mem_clos_aux _ g hg rfl
  · rw [Subgroup.closure_le]
    rintro x (rfl | rfl | rfl)
    · exact T1_mem_Gamma2
    · exact T2_mem_Gamma2
    · rw [SetLike.mem_coe, mem_Gamma2_iff]; simp

/-- Paper: §2.2, eq. (2.8), p. 8. The subgroup $\Xi := \langle C_1, C_2 \rangle < \Gamma$. -/
def Xi : Subgroup Gamma := Subgroup.closure {C1Gamma, C2Gamma}

/-- Non-vacuity witness: $C_1 \in \Xi$. -/
theorem C1Gamma_mem_Xi : C1Gamma ∈ Xi :=
  Subgroup.subset_closure (Set.mem_insert _ _)

/-- Non-vacuity witness: $C_2 \in \Xi$. -/
theorem C2Gamma_mem_Xi : C2Gamma ∈ Xi :=
  Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)

section

private theorem intCast_map_mul (M N : Matrix (Fin 4) (Fin 4) ℤ) :
    (M * N).map (Int.cast : ℤ → ℚ) = M.map (Int.cast : ℤ → ℚ) * N.map (Int.cast : ℤ → ℚ) :=
  Matrix.map_mul (f := Int.castRingHom ℚ)

private theorem isUnit_det_J : IsUnit J.det := by
  rw [det_J]; norm_num

private theorem conj_cancel (X : Matrix (Fin 4) (Fin 4) ℚ) : J * (J⁻¹ * X * J) * J⁻¹ = X := by
  simp only [Matrix.mul_assoc, mul_nonsing_inv _ isUnit_det_J, Matrix.mul_one]
  rw [← Matrix.mul_assoc, mul_nonsing_inv _ isUnit_det_J, Matrix.one_mul]

private theorem conj_spinRho_mul (g h : SpecialLinearGroup (Fin 2) ℤ) :
    J * (spinRho (g * h)).map (Int.cast : ℤ → ℚ) * J⁻¹ =
      (J * (spinRho h).map (Int.cast : ℤ → ℚ) * J⁻¹) *
        (J * (spinRho g).map (Int.cast : ℤ → ℚ) * J⁻¹) := by
  rw [spinRho_mul, intCast_map_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc J⁻¹ J, nonsing_inv_mul _ isUnit_det_J, Matrix.one_mul]

private theorem conj_spinRho_one :
    J * (spinRho (1 : SpecialLinearGroup (Fin 2) ℤ)).map (Int.cast : ℤ → ℚ) * J⁻¹ = 1 := by
  rw [spinRho_one, Matrix.map_one (Int.cast : ℤ → ℚ) Int.cast_zero Int.cast_one, Matrix.mul_one,
    mul_nonsing_inv _ isUnit_det_J]

private theorem spinRho_neg_one : spinRho (-1 : SpecialLinearGroup (Fin 2) ℤ) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [spinRho]

private theorem Gamma_map_mul (x y : Gamma) :
    ((x * y).val.val).map (Int.cast : ℤ → ℚ) =
      (x.val.val).map (Int.cast : ℤ → ℚ) * (y.val.val).map (Int.cast : ℤ → ℚ) :=
  intCast_map_mul _ _

private theorem Gamma_map_inv_mul (x : Gamma) :
    ((x⁻¹).val.val).map (Int.cast : ℤ → ℚ) * (x.val.val).map (Int.cast : ℤ → ℚ) = 1 := by
  rw [← Gamma_map_mul, inv_mul_cancel]
  exact Matrix.map_one (Int.cast : ℤ → ℚ) Int.cast_zero Int.cast_one

private theorem Gamma_map_mul_inv (x : Gamma) :
    (x.val.val).map (Int.cast : ℤ → ℚ) * ((x⁻¹).val.val).map (Int.cast : ℤ → ℚ) = 1 := by
  rw [← Gamma_map_mul, mul_inv_cancel]
  exact Matrix.map_one (Int.cast : ℤ → ℚ) Int.cast_zero Int.cast_one

/-- If `X * Y = 1`, `Y' * X = 1` then `Y' = Y`. -/
private theorem left_inv_eq {X Y Y' : Matrix (Fin 4) (Fin 4) ℚ} (h1 : X * Y = 1)
    (h2 : Y' * X = 1) : Y' = Y := by
  calc Y' = Y' * (X * Y) := by rw [h1, Matrix.mul_one]
    _ = Y := by rw [← Matrix.mul_assoc, h2, Matrix.one_mul]

private theorem C1Gamma_conj : (C1Gamma.val.val).map (Int.cast : ℤ → ℚ) =
    J * (spinRho T1).map (Int.cast : ℤ → ℚ) * J⁻¹ := by
  rw [spinRho_T1, ← C1Tilde_eq, conj_cancel]; rfl

private theorem C2Gamma_conj : (C2Gamma.val.val).map (Int.cast : ℤ → ℚ) =
    J * (spinRho T2).map (Int.cast : ℤ → ℚ) * J⁻¹ := by
  rw [spinRho_T2, ← C2Tilde_eq, conj_cancel]; rfl

end

/-- Paper: §2.2, eq. (2.8), p. 8, inclusion $\Xi \subseteq J \cdot \rho(\Lambda(2)) \cdot J^{-1}$:
every $\xi \in \Xi$ equals $J \rho(g) J^{-1}$ for some $g \in \Gamma(2) \le \mathrm{SL}_2(\mathbb{Z})$. -/
theorem exists_Gamma2_of_mem_Xi (ξ : Gamma) (hξ : ξ ∈ Xi) :
    ∃ g ∈ CongruenceSubgroup.Gamma 2,
      (ξ.val.val).map (Int.cast : ℤ → ℚ) = J * (spinRho g).map (Int.cast : ℤ → ℚ) * J⁻¹ := by
  induction hξ using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact ⟨T1, T1_mem_Gamma2, C1Gamma_conj⟩
    · exact ⟨T2, T2_mem_Gamma2, C2Gamma_conj⟩
  | one =>
    refine ⟨1, Subgroup.one_mem _, ?_⟩
    rw [conj_spinRho_one]
    exact Matrix.map_one (Int.cast : ℤ → ℚ) Int.cast_zero Int.cast_one
  | mul x y _ _ hx hy =>
    obtain ⟨g1, hg1, e1⟩ := hx
    obtain ⟨g2, hg2, e2⟩ := hy
    exact ⟨g2 * g1, mul_mem hg2 hg1, by rw [Gamma_map_mul, e1, e2, conj_spinRho_mul]⟩
  | inv x _ hx =>
    obtain ⟨g, hg, e⟩ := hx
    refine ⟨g⁻¹, inv_mem hg, left_inv_eq (X := (x.val.val).map (Int.cast : ℤ → ℚ)) ?_
      (Gamma_map_inv_mul x)⟩
    rw [e, ← conj_spinRho_mul, inv_mul_cancel, conj_spinRho_one]

/-- Paper: §2.2, eq. (2.8), p. 8, inclusion $J \cdot \rho(\Lambda(2)) \cdot J^{-1} \subseteq \Xi$:
for every $g \in \Gamma(2) \le \mathrm{SL}_2(\mathbb{Z})$, $J \rho(g) J^{-1}$ is (the image over
`ℚ` of) an element of $\Xi \le \Gamma$. -/
theorem exists_mem_Xi_of_mem_Gamma2 (g : SpecialLinearGroup (Fin 2) ℤ)
    (hg : g ∈ CongruenceSubgroup.Gamma 2) :
    ∃ ξ ∈ Xi,
      (ξ.val.val).map (Int.cast : ℤ → ℚ) = J * (spinRho g).map (Int.cast : ℤ → ℚ) * J⁻¹ := by
  rw [Gamma2_eq_closure] at hg
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl | rfl
    · exact ⟨C1Gamma, C1Gamma_mem_Xi, C1Gamma_conj⟩
    · exact ⟨C2Gamma, C2Gamma_mem_Xi, C2Gamma_conj⟩
    · refine ⟨1, Subgroup.one_mem _, ?_⟩
      rw [spinRho_neg_one, ← spinRho_one, conj_spinRho_one]
      exact Matrix.map_one (Int.cast : ℤ → ℚ) Int.cast_zero Int.cast_one
  | one =>
    refine ⟨1, Subgroup.one_mem _, ?_⟩
    rw [conj_spinRho_one]
    exact Matrix.map_one (Int.cast : ℤ → ℚ) Int.cast_zero Int.cast_one
  | mul x y _ _ hx hy =>
    obtain ⟨ξ1, h1, e1⟩ := hx
    obtain ⟨ξ2, h2, e2⟩ := hy
    exact ⟨ξ2 * ξ1, mul_mem h2 h1, by rw [Gamma_map_mul, e1, e2, conj_spinRho_mul]⟩
  | inv x _ hx =>
    obtain ⟨ξ, hξ, e⟩ := hx
    refine ⟨ξ⁻¹, inv_mem hξ, left_inv_eq (X := (ξ.val.val).map (Int.cast : ℤ → ℚ)) ?_
      (Gamma_map_inv_mul ξ)⟩
    rw [e, ← conj_spinRho_mul, inv_mul_cancel, conj_spinRho_one]

section

private theorem mk_Gamma2 (a b x y : ℤ) (hdet : a * y - 2 * x * b = 1) (ha : a % 2 = 1)
    (hb : b % 2 = 0) (hy : y % 2 = 1) :
    ∃ g ∈ CongruenceSubgroup.Gamma 2, g 0 1 = 2 * x ∧ g 1 1 = y := by
  refine ⟨(⟨!![a, 2 * x; b, y], by rw [Matrix.det_fin_two_of]; exact hdet⟩ :
    SpecialLinearGroup (Fin 2) ℤ), ?_, rfl, rfl⟩
  refine (mem_Gamma2_iff _).2 ⟨ha, ?_, hb, hy⟩
  change (2 * x) % 2 = 0
  omega

end

/-- Paper: §2.2, p. 8. "Whenever $(2x, y) = 1$, there is an element
$\begin{pmatrix} * & 2x \\ * & y \end{pmatrix} \in \Lambda(2)$." -/
theorem exists_mem_Gamma2_of_gcd_eq_one (x y : ℤ) (hxy : Int.gcd (2 * x) y = 1) :
    ∃ g ∈ CongruenceSubgroup.Gamma 2, g 0 1 = 2 * x ∧ g 1 1 = y := by
  have hb := Int.gcd_eq_gcd_ab (2 * x) y
  rw [hxy, Nat.cast_one] at hb
  set u := Int.gcdA (2 * x) y
  set v := Int.gcdB (2 * x) y
  have hodd : Odd (y * v) := ⟨-(x * u), by linear_combination (-1 : ℤ) * hb⟩
  rw [Int.odd_mul] at hodd
  have hy := Int.odd_iff.mp hodd.1
  have hv := Int.odd_iff.mp hodd.2
  rcases Int.emod_two_eq_zero_or_one u with hu | hu
  · exact mk_Gamma2 v (-u) x y (by linear_combination -hb) hv (by omega) hy
  · exact mk_Gamma2 (v + 2 * x) (-u + y) x y (by linear_combination -hb) (by omega) (by omega) hy

/-- Paper: §2.2, eq. (2.9), p. 8. Combination of `exists_mem_Gamma2_of_gcd_eq_one` and
`exists_mem_Xi_of_mem_Gamma2`: when $(2x, y) = 1$ there is $\xi \in \Xi$ with
$\xi = J \rho\begin{pmatrix} * & 2x \\ * & y\end{pmatrix} J^{-1}$. -/
theorem exists_xi (x y : ℤ) (hxy : Int.gcd (2 * x) y = 1) :
    ∃ ξ ∈ Xi, ∃ g ∈ CongruenceSubgroup.Gamma 2, g 0 1 = 2 * x ∧ g 1 1 = y ∧
      (ξ.val.val).map (Int.cast : ℤ → ℚ) = J * (spinRho g).map (Int.cast : ℤ → ℚ) * J⁻¹ := by
  obtain ⟨g, hg, h1, h2⟩ := exists_mem_Gamma2_of_gcd_eq_one x y hxy
  obtain ⟨ξ, hξ, e⟩ := exists_mem_Xi_of_mem_Gamma2 g hg
  exact ⟨ξ, hξ, g, hg, h1, h2, e⟩

/-- Paper: §2.2, eq. (2.9), p. 8. The element
$\xi_{x,y} := J \cdot \rho\begin{pmatrix} * & 2x \\ * & y \end{pmatrix} \cdot J^{-1} \in \Xi$,
for $(2x, y) = 1$ (a choice is made among the possible `*` entries; the paper leaves it
unspecified and only the first and last rows, which do not depend on the choice, are used).
Junk value `1` when $(2x, y) \ne 1$. -/
noncomputable def xiXY (x y : ℤ) : Gamma :=
  if h : Int.gcd (2 * x) y = 1 then Classical.choose (exists_xi x y h) else 1

/-- Paper: §2.2, eq. (2.9), p. 8. $\xi_{x,y} \in \Xi$. -/
theorem xiXY_mem_Xi (x y : ℤ) : xiXY x y ∈ Xi := by
  unfold xiXY
  split_ifs with h
  · exact (Classical.choose_spec (exists_xi x y h)).1
  · exact Subgroup.one_mem _

/-- Paper: §2.2, eq. (2.9), p. 8. Defining property of $\xi_{x,y}$ when $(2x, y) = 1$. -/
theorem xiXY_spec (x y : ℤ) (hxy : Int.gcd (2 * x) y = 1) :
    ∃ g ∈ CongruenceSubgroup.Gamma 2, g 0 1 = 2 * x ∧ g 1 1 = y ∧
      ((xiXY x y).val.val).map (Int.cast : ℤ → ℚ) =
        J * (spinRho g).map (Int.cast : ℤ → ℚ) * J⁻¹ := by
  unfold xiXY
  split_ifs
  exact (Classical.choose_spec (exists_xi x y hxy)).2

section

/-- Rows 0 and 3 of `J ρ(g) J⁻¹`. -/
private theorem conj_rows (ξ : Gamma) (g : SpecialLinearGroup (Fin 2) ℤ)
    (e : (ξ.val.val).map (Int.cast : ℤ → ℚ) = J * (spinRho g).map (Int.cast : ℤ → ℚ) * J⁻¹) :
    ξ.val.val 0 = eVec 0 ∧
      ξ.val.val 3 = ![g 0 1 ^ 2 + g 0 1 * g 1 1 + g 1 1 ^ 2 - 1, g 0 1 ^ 2 + g 0 1 * g 1 1,
        -(g 0 1 * g 1 1), g 0 1 * g 1 1 + g 1 1 ^ 2] := by
  rw [inv_J] at e
  have key : ∀ i j, ((ξ.val.val i j : ℤ) : ℚ) = (J * (spinRho g).map (Int.cast : ℤ → ℚ) * Jinv) i j :=
    fun i j => by rw [← e]; rfl
  constructor
  · funext j
    have := key 0 j
    simp only [Matrix.mul_apply, Fin.sum_univ_four] at this
    fin_cases j <;> simp [J, Jinv, spinRho, eVec] at this ⊢ <;> exact_mod_cast this
  · funext j
    have := key 3 j
    simp only [Matrix.mul_apply, Fin.sum_univ_four] at this
    fin_cases j <;> simp [J, Jinv, spinRho] at this ⊢ <;>
      · apply Int.cast_injective (α := ℚ)
        push_cast
        rw [this]
        ring

end

/-- Paper: §2.2, eq. (2.9), p. 8. The first row of $\xi_{x,y}$ is $(1, 0, 0, 0)$. -/
theorem xiXY_row_zero (x y : ℤ) (hxy : Int.gcd (2 * x) y = 1) :
    (xiXY x y).val.val 0 = eVec 0 := by
  obtain ⟨g, -, -, -, e⟩ := xiXY_spec x y hxy
  exact (conj_rows _ g e).1

/-- Paper: §2.2, eq. (2.9), p. 8. The last row of $\xi_{x,y}$ is
$(4x^2 + 2xy + y^2 - 1,\ 4x^2 + 2xy,\ -2xy,\ 2xy + y^2) = w_{x,y}^t$. -/
theorem xiXY_row_three (x y : ℤ) (hxy : Int.gcd (2 * x) y = 1) :
    (xiXY x y).val.val 3 = wVec x y := by
  obtain ⟨g, -, h1, h2, e⟩ := xiXY_spec x y hxy
  rw [(conj_rows _ g e).2, h1, h2]
  funext j
  fin_cases j <;> simp [wVec] <;> ring

/-- Paper: §2.2, eq. (2.10), p. 8. $w_{x,y} = \xi_{x,y}^t \cdot e_4$. -/
theorem transpose_xiXY_mulVec_eVec_three (x y : ℤ) (hxy : Int.gcd (2 * x) y = 1) :
    ((xiXY x y).val.val)ᵀ.mulVec (eVec 3) = wVec x y := by
  have : eVec 3 = Pi.single 3 1 := by
    funext i; simp [eVec, Pi.single_apply]
  rw [this, Matrix.mulVec_single_one, ← xiXY_row_three x y hxy]
  rfl

section

private theorem vGamma_mul (v₀ : Fin 4 → ℤ) (ξ γ : Gamma) :
    vGamma v₀ (ξ * γ) = ξ.val.val.mulVec (vGamma v₀ γ) := by
  simp only [vGamma, Subgroup.coe_mul, Units.val_mul, Matrix.mulVec_mulVec]

private theorem mulVec_apply_eq_stdInner (M : Matrix (Fin 4) (Fin 4) ℤ) (v : Fin 4 → ℤ) (i : Fin 4) :
    M.mulVec v i = stdInner (M i) v := rfl

end

/-- Paper: Lemma 2.1, eq. (2.12), p. 9 (first equality).
$\langle e_4, \xi_{x,y} \cdot \gamma \cdot v_0 \rangle = \langle w_{x,y}, \gamma \cdot v_0 \rangle$
for a primitive root quadruple `v₀`, $(2x, y) = 1$, and $\gamma \in \Gamma$. -/
theorem lemma_2_1_inner_eq (v₀ : Fin 4 → ℤ) (hv₀ : IsPrimitiveRootQuadruple v₀)
    (x y : ℤ) (hxy : Int.gcd (2 * x) y = 1) (γ : Gamma) :
    stdInner (eVec 3) (vGamma v₀ (xiXY x y * γ)) = stdInner (wVec x y) (vGamma v₀ γ) := by
  rw [stdInner_eVec, vGamma_mul, mulVec_apply_eq_stdInner, xiXY_row_three x y hxy]

/-- Paper: Lemma 2.1, eqs. (2.12)–(2.13), p. 9 (second equality).
$\langle w_{x,y}, \gamma \cdot v_0 \rangle = 4 A_\gamma x^2 + 4 B_\gamma x y + C_\gamma y^2 - a_\gamma$
for a root quadruple `v₀` (so that $B_\gamma$ is integral; `BGamma` uses integer division).
The coprimality hypothesis of the paper is not needed for this identity. -/
theorem lemma_2_1_formula (v₀ : Fin 4 → ℤ) (hv₀ : IsPrimitiveRootQuadruple v₀) (x y : ℤ)
    (γ : Gamma) :
    stdInner (wVec x y) (vGamma v₀ γ) =
      4 * AGamma v₀ γ * x ^ 2 + 4 * BGamma v₀ γ * x * y + CGamma v₀ γ * y ^ 2 - aGamma v₀ γ := by
  rw [stdInner_wVec_eq_frakFGamma hv₀.1, frakFGamma, fGamma]
  ring

/-- Paper: Lemma 2.1, p. 9 ([42]). Let $x, y \in \mathbb{Z}$ with $(2x, y) = 1$ and
$\gamma \in \Gamma$. Then $4 A_\gamma x^2 + 4 B_\gamma x y + C_\gamma y^2 - a_\gamma$ is the
curvature of some circle in the gasket $\mathscr{G}$ with root quadruple `v₀`. -/
theorem lemma_2_1 (v₀ : Fin 4 → ℤ) (hv₀ : IsPrimitiveRootQuadruple v₀) (x y : ℤ)
    (hxy : Int.gcd (2 * x) y = 1) (γ : Gamma) :
    4 * AGamma v₀ γ * x ^ 2 + 4 * BGamma v₀ γ * x * y + CGamma v₀ γ * y ^ 2 - aGamma v₀ γ ∈
      curvatures v₀ := by
  rw [← lemma_2_1_formula v₀ hv₀, ← lemma_2_1_inner_eq v₀ hv₀ x y hxy]
  exact orbit_entry_mem_curvatures v₀ _ 3

/-- Paper: Lemma 2.1 with eqs. (2.14)–(2.15), p. 9. In the notation (2.14),
$\mathfrak{f}_\gamma(2x, y) \in \mathcal{B}$ whenever $(2x, y) = 1$. -/
theorem lemma_2_1_frakFGamma (v₀ : Fin 4 → ℤ) (hv₀ : IsPrimitiveRootQuadruple v₀) (x y : ℤ)
    (hxy : Int.gcd (2 * x) y = 1) (γ : Gamma) :
    frakFGamma v₀ γ (2 * x) y ∈ curvatures v₀ := by
  rw [← stdInner_wVec_eq_frakFGamma hv₀.1, ← lemma_2_1_inner_eq v₀ hv₀ x y hxy]
  exact orbit_entry_mem_curvatures v₀ _ 3

/-- Joint non-vacuity witness for the hypotheses of Lemma 2.1: the Fig. 1 root quadruple
together with $(x, y) = (1, 3)$, $(2 \cdot 1, 3) = 1$. -/
theorem lemma_2_1_hyps_nonvacuous :
    IsPrimitiveRootQuadruple fig1Root ∧ Int.gcd (2 * 1) 3 = 1 :=
  ⟨fig1Root_isPrimitiveRootQuadruple, by decide⟩

/-- Joint non-vacuity and non-constancy witness covering `fig1Root`, `orbit`,
`CongruenceSubgroup.Gamma 2`, coprimality, `xiXY ∈ Xi`, and `xiXY 1 3 ≠ xiXY 1 1`. -/
theorem orbit_Xi_test :
    IsPrimitiveRootQuadruple fig1Root ∧ vGamma fig1Root C1Gamma ∈ orbit fig1Root ∧
    T1 ∈ CongruenceSubgroup.Gamma 2 ∧ Int.gcd (2 * 1) 3 = 1 ∧
    xiXY 1 3 ∈ Xi ∧ xiXY 1 3 ≠ xiXY 1 1 := by
  refine ⟨fig1Root_isPrimitiveRootQuadruple, ⟨C1Gamma, rfl⟩, ?_, by decide, xiXY_mem_Xi 1 3, ?_⟩
  · rw [CongruenceSubgroup.Gamma_mem]
    decide
  · intro he
    have h := xiXY_row_three 1 3 (by decide)
    rw [he, xiXY_row_three 1 1 (by decide)] at h
    exact (by decide : wVec 1 1 ≠ wVec 1 3) h

/-- Paper: §2.2, p. 9. "The value of $a_\gamma$ is unchanged under the orbit of the group (2.8)":
$a_{\xi\gamma} = a_\gamma$ for a primitive root quadruple `v₀`, $\xi \in \Xi$, and $\gamma \in \Gamma$. -/
theorem aGamma_mul_of_mem_Xi (v₀ : Fin 4 → ℤ) (hv₀ : IsPrimitiveRootQuadruple v₀)
    (ξ : Gamma) (hξ : ξ ∈ Xi) (γ : Gamma) :
    aGamma v₀ (ξ * γ) = aGamma v₀ γ := by
  obtain ⟨g, -, e⟩ := exists_Gamma2_of_mem_Xi ξ hξ
  rw [aGamma, aGamma, vGamma_mul, mulVec_apply_eq_stdInner, (conj_rows ξ g e).1, stdInner_eVec]


/-! ### Congruence subgroups -/

/-- Paper: §2.3, p. 9. "These groups all have ... finite index in $\Gamma$":
$\Gamma(q)$ has finite index in $\Gamma$ for every $q \ge 1$. -/
theorem GammaCong_finiteIndex (q : ℕ) (hq : 1 ≤ q) : (GammaCong q).FiniteIndex := by
  have : NeZero q := ⟨by omega⟩
  let f : Gamma →* GL (Fin 4) (ZMod q) :=
    (Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod q))).comp Gamma.subtype
  have hker : f.ker = GammaCong q := by
    ext γ
    rw [MonoidHom.mem_ker, mem_GammaCong_iff, Units.ext_iff]
    rfl
  rw [← hker]
  infer_instance

/-- Paper: §2.3, p. 9. "These groups all have infinite index in $G(\mathbb{Z})$":
for $q \ge 1$, the relative index of $\Gamma(q)$ (viewed inside $\mathrm{GL}_4(\mathbb{Z})$) in
$G(\mathbb{Z}) = \mathrm{SO}_F(\mathbb{Z})$ is infinite (`relIndex = 0`). -/
theorem GammaCong_relIndex_SOFMod_int (q : ℕ) (hq : 1 ≤ q) :
    ((GammaCong q).map Gamma.subtype).relIndex (SOFMod ℤ) = 0 := by
  refine Subgroup.relIndex_eq_zero_of_le_left ?_ Gamma_relIndex_SOFMod_int
  rintro _ ⟨γ, -, rfl⟩
  exact γ.2

/-! ### The modified form `F̃` and the spin map `ι₀` -/

/-- Paper: §2.3, p. 10. The modified quadratic form $\tilde F(x, y, z, w) := x w + y^2 + z^2$. -/
@[expose] def FTilde (v : Fin 4 → ℝ) : ℝ := v 0 * v 3 + v 1 ^ 2 + v 2 ^ 2

/-- Paper: §2.3, p. 10. $\mathrm{SO}_{\tilde F}(\mathbb{R})$: real $4 \times 4$ matrices of
determinant $1$ preserving $\tilde F$ (acting on column vectors). -/
@[expose] def SOFTilde : Set (Matrix (Fin 4) (Fin 4) ℝ) :=
  {g | Matrix.det g = 1 ∧ ∀ v : Fin 4 → ℝ, FTilde (g.mulVec v) = FTilde v}

/-- Non-vacuity witness: $I \in \mathrm{SO}_{\tilde F}(\mathbb{R})$. -/
theorem one_mem_SOFTilde : (1 : Matrix (Fin 4) (Fin 4) ℝ) ∈ SOFTilde := by
  refine ⟨Matrix.det_one, fun v => ?_⟩
  rw [Matrix.one_mulVec]

/-- Non-degeneracy witness for `FTilde` (both signs attained) and `descartesGram`. -/
theorem form_test :
    FTilde ![1, 0, 0, 1] = 1 ∧ FTilde ![1, 0, 0, -1] = -1 ∧
    (descartesGram ℤ) 0 0 = 1 ∧ (descartesGram ℤ) 0 1 = -1 := by
  norm_num [FTilde, descartesGram]

/-- Paper: §2.3, p. 10. The printed $4 \times 4$ matrix of $\iota_0$ in terms of the real and
imaginary parts of $g = \begin{pmatrix} a + \alpha i & b + \beta i \\ c + \gamma i & d + \delta i
\end{pmatrix}$ (without the prefactor $1/|\det g|^2$). Arguments in the order
`a α b β c γ d δ`. -/
@[expose] def iota0Formula (a α b β c γ d δ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![a ^ 2 + α ^ 2, 2 * (a * c + α * γ), 2 * (c * α - a * γ), -c ^ 2 - γ ^ 2;
     a * b + α * β, b * c + a * d + β * γ + α * δ, d * α + c * β - b * γ - a * δ, -c * d - γ * δ;
     a * β - b * α, -d * α + c * β - b * γ + a * δ, -b * c + a * d - β * γ + α * δ, d * γ - c * δ;
     -b ^ 2 - β ^ 2, -2 * (b * d + β * δ), 2 * (b * δ - d * β), d ^ 2 + δ ^ 2]

/-- Paper: §2.3, p. 10. The map $\iota_0 : \mathrm{SL}(2, \mathbb{C}) \to \mathrm{SO}_{\tilde F}(\mathbb{R})$
given by the printed matrix; the prefactor $1/|\det g|^2$ equals $1$ on $\mathrm{SL}(2,\mathbb{C})$
and is omitted.
Deviation: E-204. The paper calls $\iota_0$ a homomorphism; the printed formula is an
anti-homomorphism (`iota0_mul`; `Printed.iota0_isHom` in `Sec2_Printed.lean`). -/
@[expose] def iota0 (g : SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℝ :=
  iota0Formula (g 0 0).re (g 0 0).im (g 0 1).re (g 0 1).im
    (g 1 0).re (g 1 0).im (g 1 1).re (g 1 1).im

/-- Paper: §2.3, p. 10. $\iota_0$ takes values in $\mathrm{SO}_{\tilde F}(\mathbb{R})$. -/
theorem iota0_mem_SOFTilde (g : SpecialLinearGroup (Fin 2) ℂ) : iota0 g ∈ SOFTilde := by
  sorry

/-- Paper: §2.3, p. 10. $\iota_0(I) = I$. -/
theorem iota0_one : iota0 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [iota0, iota0Formula]

/-- Paper: §2.3, p. 10. The printed formula for $\iota_0$ is an **anti**-homomorphism:
$\iota_0(gh) = \iota_0(h)\,\iota_0(g)$. -/
theorem iota0_mul (g h : SpecialLinearGroup (Fin 2) ℂ) : iota0 (g * h) = iota0 h * iota0 g := by
  simp only [iota0, iota0Formula, SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- Paper: §2.3, p. 10 (kernel of $\iota_0$). The kernel of $\iota_0$ is $\{\pm I\}$. -/
theorem iota0_eq_one_iff (g : SpecialLinearGroup (Fin 2) ℂ) : iota0 g = 1 ↔ g = 1 ∨ g = -1 := by
  sorry

/-- Paper: §2.3, p. 10 (real image of $\iota_0$).
Deviation: E-202. Over `ℝ`, $\iota_0(\mathrm{SL}_2(\mathbb{C}))$ is the identity component of
$\mathrm{SO}_{\tilde F}(\mathbb{R})$ (characterized by $0 < M_{0,0} - M_{0,3}$), excluding
e.g. $-I_4 \in \mathrm{SO}_{\tilde F}(\mathbb{R})$. -/
theorem iota0_image (M : Matrix (Fin 4) (Fin 4) ℝ) :
    (∃ g : SpecialLinearGroup (Fin 2) ℂ, iota0 g = M) ↔
    M ∈ SOFTilde ∧ 0 < M 0 0 - M 0 3 := by
  sorry

end Apollonian.Sec2
