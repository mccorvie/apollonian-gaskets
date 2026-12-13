module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
Shared definitions needed to state the target theorem (Theorem 1.2 of Bourgain–Kontorovich,
*On the local-global conjecture for integral Apollonian gaskets*, Invent. Math., 2013) in
`Challenge.lean`.

This file is intentionally minimal and dependency-light so `Challenge.lean` is easy for human
referees to audit.
-/

public section

namespace Apollonian

/-- Paper: §2.1, eq. (2.2), p. 5.
The Descartes quadratic form $F(a, b, c, d) = 2(a^2 + b^2 + c^2 + d^2) - (a + b + c + d)^2$
on integer quadruples `v : Fin 4 → ℤ`. -/
@[expose] def descartesForm (v : Fin 4 → ℤ) : ℤ :=
  2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) - (v 0 + v 1 + v 2 + v 3) ^ 2

/-- Paper: §2.1, p. 5.
The first Apollonian reflection $S_1 \in \mathrm{GL}_4(\mathbb{Z})$, replacing $a$ by
$2(b + c + d) - a$ and fixing $b, c, d$. -/
@[expose] def S1 : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of ![
    ![-1, 2, 2, 2],
    ![ 0, 1, 0, 0],
    ![ 0, 0, 1, 0],
    ![ 0, 0, 0, 1]
  ]

/-- Paper: §2.1, p. 5.
The second Apollonian reflection $S_2 \in \mathrm{GL}_4(\mathbb{Z})$, replacing $b$ by
$2(a + c + d) - b$ and fixing $a, c, d$. -/
@[expose] def S2 : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of ![
    ![ 1,  0, 0, 0],
    ![ 2, -1, 2, 2],
    ![ 0,  0, 1, 0],
    ![ 0,  0, 0, 1]
  ]

/-- Paper: §2.1, p. 5.
The third Apollonian reflection $S_3 \in \mathrm{GL}_4(\mathbb{Z})$, replacing $c$ by
$2(a + b + d) - c$ and fixing $a, b, d$. -/
@[expose] def S3 : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of ![
    ![ 1, 0,  0, 0],
    ![ 0, 1,  0, 0],
    ![ 2, 2, -1, 2],
    ![ 0, 0,  0, 1]
  ]

/-- Paper: §2.1, p. 5.
The fourth Apollonian reflection $S_4 \in \mathrm{GL}_4(\mathbb{Z})$, replacing $d$ by
$2(a + b + c) - d$ and fixing $a, b, c$. -/
@[expose] def S4 : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of ![
    ![ 1, 0, 0,  0],
    ![ 0, 1, 0,  0],
    ![ 0, 0, 1,  0],
    ![ 2, 2, 2, -1]
  ]

/-- Paper: §2.1, p. 5. $S_1^2 = I$. -/
theorem S1_mul_self : S1 * S1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Paper: §2.1, p. 5. $S_2^2 = I$. -/
theorem S2_mul_self : S2 * S2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Paper: §2.1, p. 5. $S_3^2 = I$. -/
theorem S3_mul_self : S3 * S3 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Paper: §2.1, p. 5. $S_4^2 = I$. -/
theorem S4_mul_self : S4 * S4 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- $S_1$ viewed as an element of $\mathrm{GL}_4(\mathbb{Z})$. -/
@[expose] def S1Unit : Matrix.GeneralLinearGroup (Fin 4) ℤ :=
  ⟨S1, S1, S1_mul_self, S1_mul_self⟩

/-- $S_2$ viewed as an element of $\mathrm{GL}_4(\mathbb{Z})$. -/
@[expose] def S2Unit : Matrix.GeneralLinearGroup (Fin 4) ℤ :=
  ⟨S2, S2, S2_mul_self, S2_mul_self⟩

/-- $S_3$ viewed as an element of $\mathrm{GL}_4(\mathbb{Z})$. -/
@[expose] def S3Unit : Matrix.GeneralLinearGroup (Fin 4) ℤ :=
  ⟨S3, S3, S3_mul_self, S3_mul_self⟩

/-- $S_4$ viewed as an element of $\mathrm{GL}_4(\mathbb{Z})$. -/
@[expose] def S4Unit : Matrix.GeneralLinearGroup (Fin 4) ℤ :=
  ⟨S4, S4, S4_mul_self, S4_mul_self⟩

/-- Paper: §2.1, eq. (2.3), p. 5.
The Apollonian group $\mathcal{A} = \langle S_1, S_2, S_3, S_4 \rangle \le \mathrm{GL}_4(\mathbb{Z})$. -/
@[expose] def apollonianGroup : Subgroup (Matrix.GeneralLinearGroup (Fin 4) ℤ) :=
  Subgroup.closure ({S1Unit, S2Unit, S3Unit, S4Unit} : Set (Matrix.GeneralLinearGroup (Fin 4) ℤ))

/-- Paper: §1.1, p. 2.
An integer quadruple `v` is primitive if its four entries have greatest common divisor `1`. -/
@[expose] def IsPrimitiveQuadruple (v : Fin 4 → ℤ) : Prop :=
  ∀ d : ℕ, (∀ i : Fin 4, (d : ℤ) ∣ v i) → d = 1

/-- Paper: §1.1, eq. (1.2), pp. 2–3; [26, Theorem 3.2].
A primitive root quadruple `v₀ = (a, b, c, d)` of an integral Apollonian gasket satisfies
Descartes' equation $F(v_0) = 0$, primitivity $\gcd(a,b,c,d) = 1$, the root-quadruple
ordering $a \le 0 \le b \le c \le d$ and $a + b + c \ge d$, and lies in the positive
Descartes cone $a + b + c + d > 0$. -/
@[expose] def IsPrimitiveRootQuadruple (v₀ : Fin 4 → ℤ) : Prop :=
  descartesForm v₀ = 0 ∧
  IsPrimitiveQuadruple v₀ ∧
  v₀ 0 ≤ 0 ∧
  0 ≤ v₀ 1 ∧
  v₀ 1 ≤ v₀ 2 ∧
  v₀ 2 ≤ v₀ 3 ∧
  v₀ 0 + v₀ 1 + v₀ 2 ≥ v₀ 3 ∧
  0 < v₀ 0 + v₀ 1 + v₀ 2 + v₀ 3

/-- Paper: §1.1, p. 2; §2.2, p. 6.
The set $\mathcal{B} = \mathcal{B}_{\mathcal{G}}$ of all integer curvatures occurring in the
Apollonian gasket with root quadruple `v₀`, realized as all coordinates of vectors in the
$\mathcal{A}$-orbit of `v₀`. -/
@[expose] def curvatures (v₀ : Fin 4 → ℤ) : Set ℤ :=
  {b : ℤ | ∃ g ∈ apollonianGroup, ∃ i : Fin 4, g.val.mulVec v₀ i = b}

/-- Paper: §1.1, p. 2.
The set $\mathcal{A} = \mathcal{A}_{\mathcal{G}}$ of admissible integers, i.e. integers
$n \in \mathbb{Z}$ congruent modulo every $q \ge 1$ to some curvature $b \in \mathcal{B}_{\mathcal{G}}$. -/
@[expose] def admissible (v₀ : Fin 4 → ℤ) : Set ℤ :=
  {n : ℤ | ∀ q : ℕ, 1 ≤ q → ∃ b ∈ curvatures v₀, (q : ℤ) ∣ (n - b)}

/-- Paper: §1.1, Theorem 1.2, p. 3.
The set of admissible integers in $[1, N]$ that are NOT curvatures of any circle in the
gasket with root quadruple `v₀`. -/
@[expose] def exceptionalSet (v₀ : Fin 4 → ℤ) (N : ℕ) : Set ℤ :=
  {n : ℤ | 1 ≤ n ∧ n ≤ (N : ℤ) ∧ n ∈ admissible v₀ ∧ n ∉ curvatures v₀}

/-- Paper: Fig. 1, p. 2 & §1.1, p. 3.
The root quadruple $v_0 = (-11, 21, 24, 28)^t$ of the example gasket in Fig. 1. -/
@[expose] def fig1Root : Fin 4 → ℤ := ![-11, 21, 24, 28]

/-- Non-vacuity witness: `fig1Root = (-11, 21, 24, 28)` is a primitive root quadruple. -/
theorem fig1Root_isPrimitiveRootQuadruple : IsPrimitiveRootQuadruple fig1Root := by
  refine ⟨by decide, ?_, by decide, by decide, by decide, by decide, by decide, by decide⟩
  intro d hd
  have h1 : (d : ℤ) ∣ 21 := hd 1
  have h2 : (d : ℤ) ∣ 24 := hd 2
  have h3 : (d : ℤ) ∣ 28 := hd 3
  have h4 : (d : ℤ) ∣ 4 := by
    have := dvd_sub h3 h2
    simpa using this
  have h5 : (d : ℤ) ∣ 3 := by
    have := dvd_sub h2 h1
    simpa using this
  have h6 : (d : ℤ) ∣ 1 := by
    have := dvd_sub h4 h5
    simpa using this
  exact Int.natCast_dvd_natCast.mp h6 |> Nat.eq_one_of_dvd_one

/-- Non-vacuity witness: `21` is a curvature in the Fig. 1 gasket. -/
theorem fig1Root_twentyOne_mem_curvatures : (21 : ℤ) ∈ curvatures fig1Root := by
  refine ⟨1, Subgroup.one_mem _, 1, ?_⟩
  decide

/-- Non-vacuity witness: `40` is a curvature in the Fig. 1 gasket (via reflection $S_4$). -/
theorem fig1Root_forty_mem_curvatures : (40 : ℤ) ∈ curvatures fig1Root := by
  refine ⟨S4Unit, Subgroup.subset_closure (by simp), 3, ?_⟩
  decide

/-- Paper: Theorem 1.2, p. 3 (Bourgain–Kontorovich Local-Global Density Theorem).
For every primitive integral Apollonian gasket (specified by its root quadruple `v₀`),
almost every admissible integer is the curvature of a circle in the gasket: there exist
`η > 0` and `C > 0` such that for all `N ≥ 1`, the number of admissible integers in `[1, N]`
not occurring as curvatures is at most `C * N ^ (1 - η)`. -/
@[expose] def TargetStatement : Prop :=
  ∀ v₀ : Fin 4 → ℤ, IsPrimitiveRootQuadruple v₀ →
    ∃ η : ℝ, 0 < η ∧ ∃ C : ℝ, 0 < C ∧
      ∀ N : ℕ, 1 ≤ N →
        ((exceptionalSet v₀ N).ncard : ℝ) ≤ C * (N : ℝ) ^ (1 - η)

end Apollonian
