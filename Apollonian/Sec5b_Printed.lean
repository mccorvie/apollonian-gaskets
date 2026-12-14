module

public import Apollonian.Sec5b1
import Apollonian.Sec5b_Imports

/-!
# Section 5.2: Printed Claims False as Stated (`Apollonian.Sec5b_Printed`)

Leaf module (nothing imports it) recording exact printed claims from Section 5.2 of
Bourgain and Kontorovich (with Appendix by Varjú), *On the local-global conjecture for
integral Apollonian gaskets*, that are false as printed, together with their refutations.

- `Printed.lemma5_5`: exact printed inequality (5.26) of Lemma 5.5 (p. 29),
  $|\mathcal{S}_f(q_0, r; n, m)| \le q_0^{-1/2}$ for $\mathfrak{f} \in \mathfrak{F}_T$
  defined by eq. (3.3). Refuted outright (`Printed.lemma5_5_false`) for every exponent
  $D \ge 3$ using the Fig. 1 occurrence `(1, S₁ S₂)` at $s = 6^{1/D}$ and
  $(q_0, r, n, m) = (2, 1, 298, 265)$ (errata `E-521`).
-/

public section

namespace Apollonian.Sec5b

/-- Paper: §5.2, Lemma 5.5, eq. (5.26), p. 29 (EXACT PRINTED CLAIM — FALSE).
Quantified over every primitive integral Apollonian gasket `v`, every scale `s > 1` with
fixed exponent `D` (`T₁ = s`, `T₂ = s^D`, `T = s · s^D`), every pair `p` occurring in the
family (3.3), every modulus `q₀ ≥ 1`, and all `r, n, m ∈ ℤ` with `(r, q₀) = 1`:
$|\mathcal{S}_f(q_0, r; n, m)| \le q_0^{-1/2}$. -/
@[expose] def Printed.lemma5_5 (D : ℝ) : Prop :=
  ∀ v : Fin 4 → ℤ, IsPrimitiveRootQuadruple v →
    ∀ (s : ℝ) (p : Gamma × Gamma), occurs v D s p →
      ∀ q₀ : ℕ, 1 ≤ q₀ → ∀ r n m : ℤ, Int.gcd r q₀ = 1 →
        ‖Sf (tag v p).form q₀ r n m‖ ≤ (q₀ : ℝ) ^ (-(1 / 2 : ℝ))

/-- Paper: §5.2, Lemma 5.5, eq. (5.26), p. 29 (REFUTATION — PROVED OUTRIGHT).
Refutation of `Printed.lemma5_5 D` for every exponent $D \ge 3$ using `occFig D hD` on
`fig1Root` with pair `(1, S₁ S₂)` at `(q₀, r, n, m) = (2, 1, 298, 265)` (errata `E-521`). -/
theorem Printed.lemma5_5_false (D : ℝ) (hD : 3 ≤ D) : ¬ Printed.lemma5_5 D := by
  intro h
  let f := (tag fig1Root (1, fig1S1S2)).form
  have hf := h fig1Root fig1Root_isPrimitiveRootQuadruple _ _ (occFig D hD)
    2 (by decide) 1 f.A f.C (by decide)
  rw [Sf_two_eq_one, norm_one, Nat.cast_ofNat] at hf
  exact (lt_irrefl (1 : ℝ)) (lt_of_le_of_lt hf (by
    rw [Real.rpow_neg (by norm_num)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by norm_num))))

end Apollonian.Sec5b
