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
  let _ := hv₀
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
  let _ := hv₀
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
  let _ := hq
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

section

/-- Hermitian 2×2 matrix associated to `v : Fin 4 → ℝ`, with `det (hermMat v) = -(FTilde v : ℂ)`. -/
private def hermMat (v : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(v 0 : ℂ), (v 1 : ℂ) + Complex.I * (v 2 : ℂ);
     (v 1 : ℂ) - Complex.I * (v 2 : ℂ), -(v 3 : ℂ)]

private theorem hermMat_injective {u v : Fin 4 → ℝ} (h : hermMat u = hermMat v) : u = v := by
  have h00 := congr_arg Complex.re (congrFun (congrFun h 0) 0)
  have h01r := congr_arg Complex.re (congrFun (congrFun h 0) 1)
  have h01i := congr_arg Complex.im (congrFun (congrFun h 0) 1)
  have h11 := congr_arg Complex.re (congrFun (congrFun h 1) 1)
  simp only [hermMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.neg_re, zero_mul, one_mul, mul_zero, sub_zero, add_zero, zero_add] at h00 h01r h01i h11
  funext i
  fin_cases i
  · exact h00
  · exact h01r
  · exact h01i
  · exact neg_inj.mp h11

private theorem hermMat_det (v : Fin 4 → ℝ) : (hermMat v).det = -(FTilde v : ℂ) := by
  simp only [hermMat, FTilde, Matrix.det_fin_two_of]
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

private theorem hermMat_iota0_mulVec (g : SpecialLinearGroup (Fin 2) ℂ) (v : Fin 4 → ℝ) :
    hermMat ((iota0 g).mulVec v) = g.val.conjTranspose * hermMat v * g.val := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    · apply Complex.ext <;>
        simp [hermMat, iota0, iota0Formula, Matrix.mulVec, dotProduct, Matrix.mul_apply,
          Matrix.conjTranspose_apply, Fin.sum_univ_two, Fin.sum_univ_four, sq] <;>
        ring

private theorem iota0_mul_aux (g h : SpecialLinearGroup (Fin 2) ℂ) :
    iota0 (g * h) = iota0 h * iota0 g := by
  apply Matrix.ext_of_mulVec_single
  intro j
  apply hermMat_injective
  calc hermMat ((iota0 (g * h)).mulVec (Pi.single j 1))
      = (g * h).val.conjTranspose * hermMat (Pi.single j 1) * (g * h).val :=
        hermMat_iota0_mulVec (g * h) _
    _ = h.val.conjTranspose * (g.val.conjTranspose * hermMat (Pi.single j 1) * g.val) * h.val := by
        rw [SpecialLinearGroup.coe_mul, Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
    _ = h.val.conjTranspose * hermMat ((iota0 g).mulVec (Pi.single j 1)) * h.val := by
        rw [← hermMat_iota0_mulVec]
    _ = hermMat ((iota0 h).mulVec ((iota0 g).mulVec (Pi.single j 1))) := by
        rw [← hermMat_iota0_mulVec]
    _ = hermMat ((iota0 h * iota0 g).mulVec (Pi.single j 1)) := by
        rw [Matrix.mulVec_mulVec]

private def slUpper (z : ℂ) : SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![1, z; 0, 1], by simp [Matrix.det_fin_two_of]⟩

private def slLower (z : ℂ) : SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![1, 0; z, 1], by simp [Matrix.det_fin_two_of]⟩

private noncomputable def slDiag (a : ℂ) (ha : a ≠ 0) : SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![a, 0; 0, a⁻¹], by simp [Matrix.det_fin_two_of, mul_inv_cancel₀ ha]⟩

private def slWeyl : SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two_of]⟩

private theorem det_block_1_2_1 (r s u v : ℝ) :
    (!![r, 0, 0, 0; 0, u, v, 0; 0, -v, u, 0; 0, 0, 0, s] : Matrix (Fin 4) (Fin 4) ℝ).det =
      r * s * (u ^ 2 + v ^ 2) := by
  rw [Matrix.det_succ_row_zero]
  have hs0 : Fin.succAbove (0 : Fin 4) 0 = 1 := by decide
  have hs1 : Fin.succAbove (0 : Fin 4) 1 = 2 := by decide
  have hs2 : Fin.succAbove (0 : Fin 4) 2 = 3 := by decide
  simp [Fin.sum_univ_four, Matrix.det_fin_three, hs0, hs1, hs2]
  ring

private theorem det_iota0_slUpper (z : ℂ) : (iota0 (slUpper z)).det = 1 := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Matrix.det_fin_three, iota0, iota0Formula, slUpper]

private theorem det_iota0_slLower (z : ℂ) : (iota0 (slLower z)).det = 1 := by
  rw [← Matrix.det_transpose, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Matrix.det_fin_three, iota0, iota0Formula, slLower]

private theorem det_iota0_slDiag (a : ℂ) (ha : a ≠ 0) : (iota0 (slDiag a ha)).det = 1 := by
  have hmul : a * a⁻¹ = 1 := mul_inv_cancel₀ ha
  have hre : a.re * (a⁻¹).re - a.im * (a⁻¹).im = 1 := by
    have := congr_arg Complex.re hmul; simpa [Complex.mul_re] using this
  have him : a.re * (a⁻¹).im + a.im * (a⁻¹).re = 0 := by
    have := congr_arg Complex.im hmul; simpa [Complex.mul_im] using this
  have hnorm : (a.re ^ 2 + a.im ^ 2) * ((a⁻¹).re ^ 2 + (a⁻¹).im ^ 2) = 1 := by
    linear_combination (a.re * (a⁻¹).re - a.im * (a⁻¹).im + 1) * hre +
      (a.re * (a⁻¹).im + a.im * (a⁻¹).re) * him
  have hM : iota0 (slDiag a ha) =
      !![a.re ^ 2 + a.im ^ 2, 0, 0, 0;
         0, a.re * (a⁻¹).re + a.im * (a⁻¹).im, (a⁻¹).re * a.im - a.re * (a⁻¹).im, 0;
         0, -((a⁻¹).re * a.im - a.re * (a⁻¹).im), a.re * (a⁻¹).re + a.im * (a⁻¹).im, 0;
         0, 0, 0, (a⁻¹).re ^ 2 + (a⁻¹).im ^ 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [iota0, iota0Formula, slDiag]; ring
  rw [hM, det_block_1_2_1]
  linear_combination ((a.re ^ 2 + a.im ^ 2) * ((a⁻¹).re ^ 2 + (a⁻¹).im ^ 2) + 1) * hnorm

private theorem det_iota0_slWeyl : (iota0 slWeyl).det = 1 := by
  have hM : iota0 slWeyl =
      (Int.castRingHom ℝ).mapMatrix
        (!![0, 0, 0, -1; 0, -1, 0, 0; 0, 0, 1, 0; -1, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℤ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [iota0, iota0Formula, slWeyl]
  have hd : (!![0, 0, 0, -1; 0, -1, 0, 0; 0, 0, 1, 0; -1, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℤ).det = 1 := by
    decide
  rw [hM, ← RingHom.map_det, hd, map_one]

private theorem det_iota0 (g : SpecialLinearGroup (Fin 2) ℂ) : (iota0 g).det = 1 := by
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have := g.prop; rwa [Matrix.det_fin_two] at this
  by_cases ha : g 0 0 = 0
  · have hbc : -(g 0 1 * g 1 0) = 1 := by simpa [ha] using hdet
    have hc : g 1 0 ≠ 0 := by intro h; simp [h] at hbc
    have hb : g 0 1 = -(g 1 0)⁻¹ := by
      apply mul_right_cancel₀ hc
      rw [neg_mul, inv_mul_cancel₀ hc]
      linear_combination -hbc
    have hfac : g = slWeyl * (slDiag (g 1 0) hc * slUpper (g 1 1 / g 1 0)) := by
      ext i j
      rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul]
      fin_cases i <;> fin_cases j <;>
        simp [slWeyl, slDiag, slUpper, Matrix.mul_apply, Fin.sum_univ_two, ha, hb,
          mul_div_cancel₀ _ hc]
    rw [hfac, iota0_mul_aux, iota0_mul_aux, Matrix.det_mul, Matrix.det_mul,
      det_iota0_slUpper, det_iota0_slDiag, det_iota0_slWeyl]
    ring
  · have hd : g 1 1 = (g 0 1 * g 1 0 + 1) / g 0 0 := by
      apply mul_left_cancel₀ ha
      rw [mul_div_cancel₀ _ ha]
      linear_combination hdet
    have hfac : g = slLower (g 1 0 / g 0 0) * (slDiag (g 0 0) ha * slUpper (g 0 1 / g 0 0)) := by
      ext i j
      rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul]
      fin_cases i <;> fin_cases j <;>
        simp [slLower, slDiag, slUpper, Matrix.mul_apply, Fin.sum_univ_two,
          mul_div_cancel₀ _ ha, div_mul_cancel₀ _ ha]
      · rw [hd]; field_simp [ha]
    rw [hfac, iota0_mul_aux, iota0_mul_aux, Matrix.det_mul, Matrix.det_mul,
      det_iota0_slUpper, det_iota0_slDiag, det_iota0_slLower]
    ring

end

/-- Paper: §2.3, p. 10. $\iota_0$ takes values in $\mathrm{SO}_{\tilde F}(\mathbb{R})$. -/
theorem iota0_mem_SOFTilde (g : SpecialLinearGroup (Fin 2) ℂ) : iota0 g ∈ SOFTilde := by
  refine ⟨det_iota0 g, fun v => ?_⟩
  have h1 := congr_arg Matrix.det (hermMat_iota0_mulVec g v)
  rw [hermMat_det, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, g.prop,
    hermMat_det] at h1
  simp only [star_one, one_mul, mul_one, neg_inj] at h1
  exact Complex.ofReal_injective h1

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
  constructor
  · intro h
    have h00 : (g 0 0).re ^ 2 + (g 0 0).im ^ 2 = 1 := by
      simpa [iota0, iota0Formula] using congrFun (congrFun h 0) 0
    have h03 : -((g 1 0).re ^ 2) - (g 1 0).im ^ 2 = 0 := by
      simpa [iota0, iota0Formula] using congrFun (congrFun h 0) 3
    have h30 : -((g 0 1).re ^ 2) - (g 0 1).im ^ 2 = 0 := by
      simpa [iota0, iota0Formula] using congrFun (congrFun h 3) 0
    have hc : (g 1 0).re = 0 := by nlinarith [sq_nonneg (g 1 0).re, sq_nonneg (g 1 0).im]
    have hγ : (g 1 0).im = 0 := by nlinarith [sq_nonneg (g 1 0).re, sq_nonneg (g 1 0).im]
    have hb : (g 0 1).re = 0 := by nlinarith [sq_nonneg (g 0 1).re, sq_nonneg (g 0 1).im]
    have hβ : (g 0 1).im = 0 := by nlinarith [sq_nonneg (g 0 1).re, sq_nonneg (g 0 1).im]
    have h11 : (g 0 0).re * (g 1 1).re + (g 0 0).im * (g 1 1).im = 1 := by
      have := congrFun (congrFun h 1) 1
      simpa [iota0, iota0Formula, hb, hβ, hc, hγ] using this
    have h12 : (g 1 1).re * (g 0 0).im - (g 0 0).re * (g 1 1).im = 0 := by
      have := congrFun (congrFun h 1) 2
      simpa [iota0, iota0Formula, hb, hβ, hc, hγ] using this
    have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
      have := g.prop; rwa [Matrix.det_fin_two] at this
    have hdet_re : (g 0 0).re * (g 1 1).re - (g 0 0).im * (g 1 1).im = 1 := by
      have := congr_arg Complex.re hdet
      simpa [Complex.sub_re, Complex.mul_re, hb, hβ, hc, hγ] using this
    have hdet_im : (g 0 0).re * (g 1 1).im + (g 0 0).im * (g 1 1).re = 0 := by
      have := congr_arg Complex.im hdet
      simpa [Complex.sub_im, Complex.mul_im, hb, hβ, hc, hγ] using this
    have had : (g 0 0).re * (g 1 1).re = 1 := by linarith
    have ha_ne : (g 0 0).re ≠ 0 := fun h0 => by rw [h0, zero_mul] at had; norm_num at had
    have hd_ne : (g 1 1).re ≠ 0 := fun h0 => by rw [h0, mul_zero] at had; norm_num at had
    have hα : (g 0 0).im = 0 := by
      have : (g 0 0).im * (g 1 1).re = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_right hd_ne
    have hδ : (g 1 1).im = 0 := by
      have : (g 0 0).re * (g 1 1).im = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left ha_ne
    have ha_sq : (g 0 0).re ^ 2 = 1 := by nlinarith
    rcases sq_eq_one_iff.mp ha_sq with ha1 | ha1
    · left
      have hd1 : (g 1 1).re = 1 := by nlinarith
      ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
        simp [ha1, hα, hb, hβ, hc, hγ, hd1, hδ]
    · right
      have hd1 : (g 1 1).re = -1 := by nlinarith
      ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
        simp [ha1, hα, hb, hβ, hc, hγ, hd1, hδ]
  · rintro (rfl | rfl)
    · exact iota0_one
    · ext i j; fin_cases i <;> fin_cases j <;> simp [iota0, iota0Formula]

section

private def P0 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 1;
     0, 1, 0, 0;
     0, 0, 1, 0;
     1, 0, 0, -1]

private noncomputable def P0inv : Matrix (Fin 4) (Fin 4) ℝ :=
  !![(1 / 2 : ℝ), 0, 0, 1 / 2;
     0, 1, 0, 0;
     0, 0, 1, 0;
     1 / 2, 0, 0, -(1 / 2)]

private theorem P0_mul_P0inv : P0 * P0inv = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [P0, P0inv, Matrix.mul_apply, Fin.sum_univ_four]

private theorem P0inv_mul_P0 : P0inv * P0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [P0, P0inv, Matrix.mul_apply, Fin.sum_univ_four]

private theorem FTilde_P0_mulVec (x : Fin 4 → ℝ) :
    FTilde (P0.mulVec x) = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 - x 3 ^ 2 := by
  simp [FTilde, P0, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  ring

private def block31 (R : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![R 0 0, R 0 1, R 0 2, 0;
     R 1 0, R 1 1, R 1 2, 0;
     R 2 0, R 2 1, R 2 2, 0;
     0, 0, 0, 1]

private theorem block31_mul (R S : Matrix (Fin 3) (Fin 3) ℝ) :
    block31 (R * S) = block31 R * block31 S := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [block31, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_four]

private theorem det_block31 (R : Matrix (Fin 3) (Fin 3) ℝ) : (block31 R).det = R.det := by
  rw [Matrix.det_succ_row (block31 R) 3]
  have hsub : (block31 R).submatrix (Fin.succAbove 3) (Fin.succAbove 3) = R := by
    ext i j
    have hi : Fin.succAbove (3 : Fin 4) i = i.castSucc := by fin_cases i <;> decide
    have hj : Fin.succAbove (3 : Fin 4) j = j.castSucc := by fin_cases j <;> decide
    simp only [Matrix.submatrix_apply, hi, hj]
    fin_cases i <;> fin_cases j <;> rfl
  simp only [Fin.sum_univ_four, hsub]
  simp [block31]
  norm_num

private def su2Mat (w x y z : ℝ) (h : w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![⟨w, x⟩, ⟨-z, y⟩; ⟨z, y⟩, ⟨w, -x⟩], by
    rw [Matrix.det_fin_two_of]
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.mul_re, Complex.one_re]; linear_combination h
    · simp only [Complex.sub_im, Complex.mul_im, Complex.one_im]; ring⟩

private def quatRot (w x y z : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![w ^ 2 + x ^ 2 - y ^ 2 - z ^ 2, 2 * (w * z + x * y), 2 * (z * x - w * y);
     2 * (-w * z + x * y), w ^ 2 - x ^ 2 + y ^ 2 - z ^ 2, 2 * (w * x + y * z);
     2 * (w * y + z * x), 2 * (-w * x + y * z), w ^ 2 - x ^ 2 - y ^ 2 + z ^ 2]

private theorem P0inv_mul_iota0_su2Mat_mul_P0 (w x y z : ℝ)
    (h : w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    P0inv * iota0 (su2Mat w x y z h) * P0 = block31 (quatRot w x y z) := by
  ext i j
  by_cases h33 : i = 3 ∧ j = 3
  · rcases h33 with ⟨rfl, rfl⟩
    simp [P0inv, P0, iota0, iota0Formula, su2Mat, block31, quatRot, Matrix.mul_apply,
      Fin.sum_univ_four]
    linear_combination h
  · fin_cases i <;> fin_cases j
    all_goals
      first
      | exact False.elim (h33 ⟨rfl, rfl⟩)
      | simp [P0inv, P0, iota0, iota0Formula, su2Mat, block31, quatRot, Matrix.mul_apply,
          Fin.sum_univ_four]
    all_goals ring

private theorem quatRot_eq_of_relations (R : Matrix (Fin 3) (Fin 3) ℝ) (w x y z t : ℝ)
    (ht_def : t = 1 + R 0 0 + R 1 1 + R 2 2)
    (h16 : (16 * w ^ 2 : ℝ) ≠ 0)
    (hw2 : 4 * w ^ 2 = t)
    (hx : 4 * w * x = R 1 2 - R 2 1)
    (hy : 4 * w * y = R 2 0 - R 0 2)
    (hz : 4 * w * z = R 0 1 - R 1 0)
    (hx2 : 16 * w ^ 2 * x ^ 2 = t * (1 + R 0 0 - R 1 1 - R 2 2))
    (hy2 : 16 * w ^ 2 * y ^ 2 = t * (1 - R 0 0 + R 1 1 - R 2 2))
    (hz2 : 16 * w ^ 2 * z ^ 2 = t * (1 - R 0 0 - R 1 1 + R 2 2))
    (hxy : 16 * w ^ 2 * (x * y) = t * (R 0 1 + R 1 0))
    (hyz : 16 * w ^ 2 * (y * z) = t * (R 1 2 + R 2 1))
    (hzx : 16 * w ^ 2 * (z * x) = t * (R 2 0 + R 0 2)) :
    quatRot w x y z = R := by
  ext i j
  fin_cases i <;> fin_cases j <;> (simp [quatRot]; apply mul_left_cancel₀ h16)
  · linear_combination (4 * w ^ 2 + t - 4 * R 0 0) * hw2 + t * ht_def + hx2 - hy2 - hz2
  · linear_combination 8 * w ^ 2 * hz + 2 * (R 0 1 - R 1 0) * hw2 + 2 * hxy - 4 * R 0 1 * hw2
  · linear_combination -8 * w ^ 2 * hy - 2 * (R 2 0 - R 0 2) * hw2 + 2 * hzx - 4 * R 0 2 * hw2
  · linear_combination -8 * w ^ 2 * hz - 2 * (R 0 1 - R 1 0) * hw2 + 2 * hxy - 4 * R 1 0 * hw2
  · linear_combination (4 * w ^ 2 + t - 4 * R 1 1) * hw2 + t * ht_def - hx2 + hy2 - hz2
  · linear_combination 8 * w ^ 2 * hx + 2 * (R 1 2 - R 2 1) * hw2 + 2 * hyz - 4 * R 1 2 * hw2
  · linear_combination 8 * w ^ 2 * hy + 2 * (R 2 0 - R 0 2) * hw2 + 2 * hzx - 4 * R 2 0 * hw2
  · linear_combination -8 * w ^ 2 * hx - 2 * (R 1 2 - R 2 1) * hw2 + 2 * hyz - 4 * R 2 1 * hw2
  · linear_combination (4 * w ^ 2 + t - 4 * R 2 2) * hw2 + t * ht_def - hx2 - hy2 + hz2

private theorem exists_su2_of_so3_pos_trace (R : Matrix (Fin 3) (Fin 3) ℝ)
    (hO : Rᵀ * R = 1) (hdet : R.det = 1) (ht : 0 < 1 + R 0 0 + R 1 1 + R 2 2) :
    ∃ U : SpecialLinearGroup (Fin 2) ℂ, P0inv * iota0 U * P0 = block31 R := by
  have hadj : R.adjugate = Rᵀ := by
    calc R.adjugate = 1 * R.adjugate := (Matrix.one_mul _).symm
      _ = (Rᵀ * R) * R.adjugate := by rw [hO]
      _ = Rᵀ * (R * R.adjugate) := Matrix.mul_assoc _ _ _
      _ = Rᵀ * 1 := by rw [Matrix.mul_adjugate, hdet, one_smul]
      _ = Rᵀ := Matrix.mul_one _
  have hO' : R * Rᵀ = 1 := by
    rw [← hadj, Matrix.mul_adjugate, hdet, one_smul]
  have hcol_d : ∀ i, R 0 i ^ 2 + R 1 i ^ 2 + R 2 i ^ 2 = 1 := by
    intro i
    have := congrFun (congrFun hO i) i
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.sum_univ_three, sq] using this
  have hcol_o : ∀ i j, i ≠ j → R 0 i * R 0 j + R 1 i * R 1 j + R 2 i * R 2 j = 0 := by
    intro i j hij
    have := congrFun (congrFun hO i) j
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, hij, Fin.sum_univ_three] using this
  have hrow_d : ∀ i, R i 0 ^ 2 + R i 1 ^ 2 + R i 2 ^ 2 = 1 := by
    intro i
    have := congrFun (congrFun hO' i) i
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.sum_univ_three, sq] using this
  have hrow_o : ∀ i j, i ≠ j → R i 0 * R j 0 + R i 1 * R j 1 + R i 2 * R j 2 = 0 := by
    intro i j hij
    have := congrFun (congrFun hO' i) j
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, hij, Fin.sum_univ_three] using this
  have hc00 : R 1 1 * R 2 2 - R 1 2 * R 2 1 = R 0 0 := by
    simpa [Matrix.adjugate_fin_three] using congrFun (congrFun hadj 0) 0
  have hc01 : -(R 0 1 * R 2 2) + R 0 2 * R 2 1 = R 1 0 := by
    simpa [Matrix.adjugate_fin_three] using congrFun (congrFun hadj 0) 1
  have hc02 : R 0 1 * R 1 2 - R 0 2 * R 1 1 = R 2 0 := by
    simpa [Matrix.adjugate_fin_three] using congrFun (congrFun hadj 0) 2
  have hc10 : -(R 1 0 * R 2 2) + R 1 2 * R 2 0 = R 0 1 := by
    simpa [Matrix.adjugate_fin_three] using congrFun (congrFun hadj 1) 0
  have hc11 : R 0 0 * R 2 2 - R 0 2 * R 2 0 = R 1 1 := by
    simpa [Matrix.adjugate_fin_three] using congrFun (congrFun hadj 1) 1
  have hc12 : -(R 0 0 * R 1 2) + R 0 2 * R 1 0 = R 2 1 := by
    simpa [Matrix.adjugate_fin_three] using congrFun (congrFun hadj 1) 2
  have hc20 : R 1 0 * R 2 1 - R 1 1 * R 2 0 = R 0 2 := by
    simpa [Matrix.adjugate_fin_three] using congrFun (congrFun hadj 2) 0
  have hc21 : -(R 0 0 * R 2 1) + R 0 1 * R 2 0 = R 1 2 := by
    simpa [Matrix.adjugate_fin_three] using congrFun (congrFun hadj 2) 1
  have hc22 : R 0 0 * R 1 1 - R 0 1 * R 1 0 = R 2 2 := by
    simpa [Matrix.adjugate_fin_three] using congrFun (congrFun hadj 2) 2
  set t := 1 + R 0 0 + R 1 1 + R 2 2
  have hq0 : (R 1 2 - R 2 1) ^ 2 = t * (1 + R 0 0 - R 1 1 - R 2 2) := by
    linear_combination hrow_d 1 + hrow_d 2 - hcol_d 0 + 2 * hc00
  have hq1 : (R 2 0 - R 0 2) ^ 2 = t * (1 - R 0 0 + R 1 1 - R 2 2) := by
    linear_combination hrow_d 0 + hrow_d 2 - hcol_d 1 + 2 * hc11
  have hq2 : (R 0 1 - R 1 0) ^ 2 = t * (1 - R 0 0 - R 1 1 + R 2 2) := by
    linear_combination hrow_d 0 + hrow_d 1 - hcol_d 2 + 2 * hc22
  have hp01 : (R 1 2 - R 2 1) * (R 2 0 - R 0 2) = t * (R 0 1 + R 1 0) := by
    linear_combination hc10 + hc01 - hrow_o 0 1 (by decide) - hcol_o 0 1 (by decide)
  have hp12 : (R 2 0 - R 0 2) * (R 0 1 - R 1 0) = t * (R 1 2 + R 2 1) := by
    linear_combination hc21 + hc12 - hrow_o 1 2 (by decide) - hcol_o 1 2 (by decide)
  have hp20 : (R 0 1 - R 1 0) * (R 1 2 - R 2 1) = t * (R 2 0 + R 0 2) := by
    linear_combination hc02 + hc20 - hrow_o 0 2 (by decide) - hcol_o 0 2 (by decide)
  set w := Real.sqrt t / 2
  set x := (R 1 2 - R 2 1) / (4 * w)
  set y := (R 2 0 - R 0 2) / (4 * w)
  set z := (R 0 1 - R 1 0) / (4 * w)
  have hw_pos : 0 < w := by positivity
  have h16 : (16 * w ^ 2 : ℝ) ≠ 0 := by positivity
  have hw2 : 4 * w ^ 2 = t := by
    have hs : Real.sqrt t ^ 2 = t := Real.sq_sqrt (le_of_lt ht)
    dsimp only [w]; linear_combination hs
  have hx : 4 * w * x = R 1 2 - R 2 1 := mul_div_cancel₀ _ (by positivity)
  have hy : 4 * w * y = R 2 0 - R 0 2 := mul_div_cancel₀ _ (by positivity)
  have hz : 4 * w * z = R 0 1 - R 1 0 := mul_div_cancel₀ _ (by positivity)
  have hx2 : 16 * w ^ 2 * x ^ 2 = t * (1 + R 0 0 - R 1 1 - R 2 2) := by
    linear_combination (4 * w * x + (R 1 2 - R 2 1)) * hx + hq0
  have hy2 : 16 * w ^ 2 * y ^ 2 = t * (1 - R 0 0 + R 1 1 - R 2 2) := by
    linear_combination (4 * w * y + (R 2 0 - R 0 2)) * hy + hq1
  have hz2 : 16 * w ^ 2 * z ^ 2 = t * (1 - R 0 0 - R 1 1 + R 2 2) := by
    linear_combination (4 * w * z + (R 0 1 - R 1 0)) * hz + hq2
  have hxy : 16 * w ^ 2 * (x * y) = t * (R 0 1 + R 1 0) := by
    linear_combination (4 * w * y) * hx + (R 1 2 - R 2 1) * hy + hp01
  have hyz : 16 * w ^ 2 * (y * z) = t * (R 1 2 + R 2 1) := by
    linear_combination (4 * w * z) * hy + (R 2 0 - R 0 2) * hz + hp12
  have hzx : 16 * w ^ 2 * (z * x) = t * (R 2 0 + R 0 2) := by
    linear_combination (4 * w * x) * hz + (R 0 1 - R 1 0) * hx + hp20
  have hnorm : w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = 1 := by
    apply mul_left_cancel₀ h16
    linear_combination (4 * w ^ 2 + t - 4) * hw2 + hx2 + hy2 + hz2
  refine ⟨su2Mat w x y z hnorm, ?_⟩
  rw [P0inv_mul_iota0_su2Mat_mul_P0,
    quatRot_eq_of_relations R w x y z t rfl h16 hw2 hx hy hz hx2 hy2 hz2 hxy hyz hzx]

private theorem exists_su2_of_diag_mul {R D : Matrix (Fin 3) (Fin 3) ℝ}
    {UD : SpecialLinearGroup (Fin 2) ℂ}
    (hO : Rᵀ * R = 1) (hdet : R.det = 1)
    (hD_orth : Dᵀ * D = 1) (hD_det : D.det = 1) (hD_sq : D * D = 1)
    (hUD : P0inv * iota0 UD * P0 = block31 D)
    (ht : 0 < 1 + (D * R) 0 0 + (D * R) 1 1 + (D * R) 2 2) :
    ∃ U : SpecialLinearGroup (Fin 2) ℂ, P0inv * iota0 U * P0 = block31 R := by
  have hDR_O : (D * R)ᵀ * (D * R) = 1 := by
    calc (D * R)ᵀ * (D * R) = Rᵀ * (Dᵀ * D) * R := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hD_orth, Matrix.mul_one, hO]
  have hDR_det : (D * R).det = 1 := by rw [Matrix.det_mul, hD_det, hdet, mul_one]
  obtain ⟨U', hU'⟩ := exists_su2_of_so3_pos_trace (D * R) hDR_O hDR_det ht
  refine ⟨U' * UD, ?_⟩
  calc P0inv * iota0 (U' * UD) * P0
      = P0inv * (iota0 UD * iota0 U') * P0 := by rw [iota0_mul]
    _ = (P0inv * iota0 UD * P0) * (P0inv * iota0 U' * P0) := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc P0 P0inv, P0_mul_P0inv, Matrix.one_mul]
    _ = block31 D * block31 (D * R) := by rw [hUD, hU']
    _ = block31 (D * (D * R)) := (block31_mul _ _).symm
    _ = block31 R := by rw [← Matrix.mul_assoc, hD_sq, Matrix.one_mul]

private theorem exists_su2_of_so3 (R : Matrix (Fin 3) (Fin 3) ℝ)
    (hO : Rᵀ * R = 1) (hdet : R.det = 1) :
    ∃ U : SpecialLinearGroup (Fin 2) ℂ, P0inv * iota0 U * P0 = block31 R := by
  by_cases h0 : 0 < 1 + R 0 0 + R 1 1 + R 2 2
  · exact exists_su2_of_so3_pos_trace R hO hdet h0
  by_cases h1 : 0 < 1 + R 0 0 - R 1 1 - R 2 2
  · refine exists_su2_of_diag_mul (D := quatRot 0 1 0 0)
      (UD := su2Mat 0 1 0 0 (by norm_num)) hO hdet ?_ ?_ ?_
      (P0inv_mul_iota0_su2Mat_mul_P0 0 1 0 0 (by norm_num)) ?_
    · ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [quatRot, Matrix.mul_apply, Fin.sum_univ_three]
    · norm_num [quatRot, Matrix.det_fin_three]
    · ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [quatRot, Matrix.mul_apply, Fin.sum_univ_three]
    · simp only [quatRot, Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Matrix.cons_val, Fin.isValue]
      linarith
  by_cases h2 : 0 < 1 - R 0 0 + R 1 1 - R 2 2
  · refine exists_su2_of_diag_mul (D := quatRot 0 0 1 0)
      (UD := su2Mat 0 0 1 0 (by norm_num)) hO hdet ?_ ?_ ?_
      (P0inv_mul_iota0_su2Mat_mul_P0 0 0 1 0 (by norm_num)) ?_
    · ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [quatRot, Matrix.mul_apply, Fin.sum_univ_three]
    · norm_num [quatRot, Matrix.det_fin_three]
    · ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [quatRot, Matrix.mul_apply, Fin.sum_univ_three]
    · simp only [quatRot, Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Matrix.cons_val, Fin.isValue]
      linarith
  · have h3 : 0 < 1 - R 0 0 - R 1 1 + R 2 2 := by linarith
    refine exists_su2_of_diag_mul (D := quatRot 0 0 0 1)
      (UD := su2Mat 0 0 0 1 (by norm_num)) hO hdet ?_ ?_ ?_
      (P0inv_mul_iota0_su2Mat_mul_P0 0 0 0 1 (by norm_num)) ?_
    · ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [quatRot, Matrix.mul_apply, Fin.sum_univ_three]
    · norm_num [quatRot, Matrix.det_fin_three]
    · ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [quatRot, Matrix.mul_apply, Fin.sum_univ_three]
    · simp only [quatRot, Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Matrix.cons_val, Fin.isValue]
      linarith

private theorem exists_su2_of_fix_e0 (N : Matrix (Fin 4) (Fin 4) ℝ)
    (hN : N ∈ SOFTilde) (hfix : N.mulVec ![1, 0, 0, -1] = ![1, 0, 0, -1]) :
    ∃ U : SpecialLinearGroup (Fin 2) ℂ, iota0 U = N := by
  set Q := P0inv * N * P0
  have hQ_quad : ∀ x : Fin 4 → ℝ,
      (Q.mulVec x) 0 ^ 2 + (Q.mulVec x) 1 ^ 2 + (Q.mulVec x) 2 ^ 2 - (Q.mulVec x) 3 ^ 2 =
        x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 - x 3 ^ 2 := by
    intro x
    calc (Q.mulVec x) 0 ^ 2 + (Q.mulVec x) 1 ^ 2 + (Q.mulVec x) 2 ^ 2 - (Q.mulVec x) 3 ^ 2
        = FTilde (P0.mulVec (Q.mulVec x)) := (FTilde_P0_mulVec _).symm
      _ = FTilde (N.mulVec (P0.mulVec x)) := by
          rw [Matrix.mulVec_mulVec]
          have hPQ : P0 * Q = N * P0 := by
            dsimp only [Q]
            rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, P0_mul_P0inv, Matrix.one_mul]
          rw [hPQ, Matrix.mulVec_mulVec]
      _ = FTilde (P0.mulVec x) := hN.2 _
      _ = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 - x 3 ^ 2 := FTilde_P0_mulVec x
  have hP0_e3 : P0.mulVec ![0, 0, 0, 1] = ![1, 0, 0, -1] := by
    funext i; fin_cases i <;> norm_num [P0, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hP0inv_e0 : P0inv.mulVec ![1, 0, 0, -1] = ![0, 0, 0, 1] := by
    funext i; fin_cases i <;> norm_num [P0inv, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hQ_e3 : Q.mulVec ![0, 0, 0, 1] = ![0, 0, 0, 1] := by
    dsimp only [Q]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      hP0_e3, hfix, hP0inv_e0]
  have hQ_col3 : ∀ i : Fin 4, Q i 3 = ![0, 0, 0, 1] i := by
    intro i
    have := congrFun hQ_e3 i
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four] using this
  have hQ_row3_vec : ∀ x : Fin 4 → ℝ, (Q.mulVec x) 3 = x 3 := by
    intro x
    have h1 := hQ_quad (x + ![0, 0, 0, 1])
    have h2 := hQ_quad x
    rw [Matrix.mulVec_add, hQ_e3] at h1
    simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      add_zero] at h1
    linarith
  have hQ_row3 : ∀ j : Fin 4, Q 3 j = ![0, 0, 0, 1] j := by
    intro j
    have := hQ_row3_vec (Pi.single j 1)
    rw [Matrix.mulVec_single_one, Pi.single_apply] at this
    fin_cases j <;> simpa using this
  let R : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => Q i.castSucc j.castSucc
  have hQ_eq : Q = block31 R := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [block31, R, hQ_col3 0, hQ_col3 1, hQ_col3 2, hQ_col3 3,
        hQ_row3 0, hQ_row3 1, hQ_row3 2]
  have hR_norm : ∀ u : Fin 3 → ℝ,
      (R.mulVec u) 0 ^ 2 + (R.mulVec u) 1 ^ 2 + (R.mulVec u) 2 ^ 2 =
        u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
    intro u
    have hq := hQ_quad ![u 0, u 1, u 2, 0]
    have hQm : Q.mulVec ![u 0, u 1, u 2, 0] = ![(R.mulVec u) 0, (R.mulVec u) 1, (R.mulVec u) 2, 0] := by
      rw [hQ_eq]
      funext i; fin_cases i <;>
        simp [block31, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_four]
    rw [hQm] at hq
    simpa using hq
  have hR_orth : Rᵀ * R = 1 := by
    ext i j
    let ei : Fin 3 → ℝ := Pi.single i 1
    let ej : Fin 3 → ℝ := Pi.single j 1
    have hi := hR_norm ei
    have hj := hR_norm ej
    by_cases hij : i = j
    · subst hij
      fin_cases i <;>
        simpa [ei, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
          Matrix.mulVec_single_one, Fin.sum_univ_three, sq] using hi
    · have hij' := hR_norm (ei + ej)
      rw [Matrix.mulVec_add] at hij'
      simp only [ei, ej, Pi.add_apply, Matrix.mulVec_single_one, Matrix.col_apply] at hi hj hij'
      have hcross : R 0 i * R 0 j + R 1 i * R 1 j + R 2 i * R 2 j =
          ei 0 * ej 0 + ei 1 * ej 1 + ei 2 * ej 2 := by
        dsimp only [ei, ej]; linear_combination (hij' - hi - hj) / 2
      have hzero : ei 0 * ej 0 + ei 1 * ej 1 + ei 2 * ej 2 = 0 := by
        dsimp only [ei, ej]
        fin_cases i <;> fin_cases j <;> simp_all
      rw [hzero] at hcross
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, hij, Fin.sum_univ_three]
        using hcross
  have hR_det : R.det = 1 := by
    have hPP : P0inv.det * P0.det = 1 := by
      rw [← Matrix.det_mul, P0inv_mul_P0, Matrix.det_one]
    calc R.det = (block31 R).det := (det_block31 R).symm
      _ = Q.det := by rw [hQ_eq]
      _ = P0inv.det * N.det * P0.det := by rw [Matrix.det_mul, Matrix.det_mul]
      _ = (P0inv.det * P0.det) * N.det := by ring
      _ = 1 := by rw [hPP, hN.1, mul_one]
  obtain ⟨U, hU⟩ := exists_su2_of_so3 R hR_orth hR_det
  refine ⟨U, ?_⟩
  rw [← hQ_eq] at hU
  calc iota0 U = 1 * iota0 U * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
    _ = (P0 * P0inv) * iota0 U * (P0 * P0inv) := by rw [P0_mul_P0inv]
    _ = P0 * (P0inv * iota0 U * P0) * P0inv := by simp only [Matrix.mul_assoc]
    _ = P0 * (P0inv * N * P0) * P0inv := by rw [hU]
    _ = (P0 * P0inv) * N * (P0 * P0inv) := by simp only [Matrix.mul_assoc]
    _ = N := by rw [P0_mul_P0inv, Matrix.one_mul, Matrix.mul_one]

private theorem exists_cholesky (v : Fin 4 → ℝ) (hv0 : 0 < v 0) (hF : FTilde v = -1) :
    ∃ B : SpecialLinearGroup (Fin 2) ℂ, (iota0 B).mulVec ![1, 0, 0, -1] = v := by
  set u := Real.sqrt (v 0)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr hv0
  have hu_ne : u ≠ 0 := ne_of_gt hu_pos
  have hu2 : u ^ 2 = v 0 := Real.sq_sqrt (le_of_lt hv0)
  let B : SpecialLinearGroup (Fin 2) ℂ :=
    ⟨!![(u : ℂ), ⟨v 1 / u, v 2 / u⟩; 0, (u⁻¹ : ℂ)], by
      rw [Matrix.det_fin_two_of]
      simp only [mul_zero, sub_zero]
      exact_mod_cast mul_inv_cancel₀ hu_ne⟩
  refine ⟨B, hermMat_injective ?_⟩
  rw [hermMat_iota0_mulVec]
  have hI : hermMat ![1, 0, 0, -1] = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hermMat]
  rw [hI, Matrix.mul_one]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext
  · simp [B, hermMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
    linear_combination hu2
  · simp [B, hermMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  · simp [B, hermMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      mul_div_cancel₀ _ hu_ne]
  · simp [B, hermMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      mul_div_cancel₀ _ hu_ne]
  · simp [B, hermMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      div_mul_cancel₀ _ hu_ne]
  · simp [B, hermMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      div_mul_cancel₀ _ hu_ne]
  · simp [B, hermMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
    have hF' : v 0 * v 3 + v 1 ^ 2 + v 2 ^ 2 = -1 := hF
    field_simp [hu_ne]
    linear_combination v 3 * hu2 + hF'
  · simp [B, hermMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
    ring

end

/-- Paper: §2.3, p. 10 (real image of $\iota_0$).
Deviation: E-202. Over `ℝ`, $\iota_0(\mathrm{SL}_2(\mathbb{C}))$ is the identity component of
$\mathrm{SO}_{\tilde F}(\mathbb{R})$ (characterized by $0 < M_{0,0} - M_{0,3}$), excluding
e.g. $-I_4 \in \mathrm{SO}_{\tilde F}(\mathbb{R})$. -/
theorem iota0_image (M : Matrix (Fin 4) (Fin 4) ℝ) :
    (∃ g : SpecialLinearGroup (Fin 2) ℂ, iota0 g = M) ↔
    M ∈ SOFTilde ∧ 0 < M 0 0 - M 0 3 := by
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨iota0_mem_SOFTilde g, ?_⟩
    have hval : iota0 g 0 0 - iota0 g 0 3 =
        (g 0 0).re ^ 2 + (g 0 0).im ^ 2 + (g 1 0).re ^ 2 + (g 1 0).im ^ 2 := by
      simp [iota0, iota0Formula]; ring
    rw [hval]
    have hnn : 0 ≤ (g 0 0).re ^ 2 + (g 0 0).im ^ 2 + (g 1 0).re ^ 2 + (g 1 0).im ^ 2 := by
      positivity
    refine lt_of_le_of_ne hnn ?_
    intro h0
    have h0' : (g 0 0).re ^ 2 + (g 0 0).im ^ 2 + (g 1 0).re ^ 2 + (g 1 0).im ^ 2 = 0 := h0.symm
    have hg00 : g 0 0 = 0 := by
      apply Complex.ext <;> simp <;>
        nlinarith [sq_nonneg (g 0 0).re, sq_nonneg (g 0 0).im,
          sq_nonneg (g 1 0).re, sq_nonneg (g 1 0).im]
    have hg10 : g 1 0 = 0 := by
      apply Complex.ext <;> simp <;>
        nlinarith [sq_nonneg (g 0 0).re, sq_nonneg (g 0 0).im,
          sq_nonneg (g 1 0).re, sq_nonneg (g 1 0).im]
    have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
      have := g.prop; rwa [Matrix.det_fin_two] at this
    rw [hg00, hg10] at hdet
    norm_num at hdet
  · rintro ⟨hM, hpos⟩
    set v := M.mulVec ![1, 0, 0, -1] with hv_def
    have hv0 : 0 < v 0 := by
      have : v 0 = M 0 0 - M 0 3 := by
        simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
      rwa [this]
    have hF : FTilde v = -1 := by
      rw [hM.2]; norm_num [FTilde]
    obtain ⟨B, hB⟩ := exists_cholesky v hv0 hF
    set N := iota0 B⁻¹ * M
    have hN_mem : N ∈ SOFTilde := by
      have hBi := iota0_mem_SOFTilde B⁻¹
      refine ⟨?_, fun w => ?_⟩
      · rw [Matrix.det_mul, hBi.1, hM.1, mul_one]
      · rw [← Matrix.mulVec_mulVec, hBi.2, hM.2]
    have hN_fix : N.mulVec ![1, 0, 0, -1] = ![1, 0, 0, -1] := by
      dsimp only [N]
      rw [← Matrix.mulVec_mulVec, ← hv_def, ← hB, Matrix.mulVec_mulVec, ← iota0_mul, mul_inv_cancel,
        iota0_one, Matrix.one_mulVec]
    obtain ⟨U, hU⟩ := exists_su2_of_fix_e0 N hN_mem hN_fix
    refine ⟨U * B, ?_⟩
    rw [iota0_mul, hU]
    dsimp only [N]
    rw [← Matrix.mul_assoc, ← iota0_mul, inv_mul_cancel, iota0_one, Matrix.one_mul]

end Apollonian.Sec2
