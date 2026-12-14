module

public import Apollonian.Appendix
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Complex.Basic

/-!
# Appendix (by P. P. Varjú), Part 2: Markov operator, `λ₁'`, and Lemma A.2 (pp. 53–56)

Continuation of `Apollonian.Appendix`. Theorem A.1 is stated and proved in `Apollonian.Appendixc`
after Lemma A.4 (`Forward proof: Apollonian.Appendixc`).

## Conventions

* $L^2(G)$ for a finite group `G` is the space of functions `G → ℂ` with counting measure. We
  use the explicit inner product `l2Inner f h = ∑ x, f x * conj (h x)`, **linear in the first
  argument** as in the paper (Mathlib's `inner` is conjugate-linear in the first argument; we do
  not use it). The Rayleigh quotients `re (l2Inner (T f) f)` do not depend on this choice.
* `λ₁'(G, S)` is defined variationally (`lambda1`) as the supremum of the Rayleigh quotient of
  `T_{G,S}` over unit vectors orthogonal to the constants; `exists_eigenfunction_lambda1` and
  `eigenvalue_le_lambda1` identify it with the paper's second largest eigenvalue (counted with
  multiplicity) when `S` is symmetric and `G` is nontrivial. For the trivial group the set is
  empty and `lambda1 = sSup ∅ = 0` (the paper's $\lambda_1'$ does not exist there).
-/

open scoped MatrixGroups

public section

namespace Apollonian

namespace Appendix

/-! ### 4. The Markov operator `T_{G,S}` and `λ₁'(G, S)` -/

section Markov

variable {G : Type*} [Group G]

/-- Paper: Appendix, p. 53. The Markov operator on $L^2(G)$,
$T_{G,S} f(g) = \frac{1}{|S|} \sum_{\gamma \in S} f(\gamma g)$ (for `S = ∅` this is `0`). -/
noncomputable def markovOp (S : Finset G) : (G → ℂ) →ₗ[ℂ] (G → ℂ) :=
  (S.card : ℂ)⁻¹ • ∑ γ ∈ S, LinearMap.funLeft ℂ ℂ (fun g : G => γ * g)

theorem markovOp_apply (S : Finset G) (f : G → ℂ) (g : G) :
    markovOp S f g = (S.card : ℂ)⁻¹ * ∑ γ ∈ S, f (γ * g) := by
  simp [markovOp, LinearMap.funLeft]

/-- Sanity witness (p. 53, $\lambda_0'(G, S) = 1$): for nonempty `S`, the constant function `1`
is fixed by $T_{G,S}$. -/
theorem markovOp_one (S : Finset G) (hS : S.Nonempty) : markovOp S 1 = 1 := by
  funext g
  rw [markovOp_apply]
  simp [Finset.sum_const, hS.card_pos.ne']

/-- The $L^2(G)$ inner product with counting measure,
$\langle f, h \rangle = \sum_{x \in G} f(x) \overline{h(x)}$ — **linear in the first argument**
(paper convention; opposite to Mathlib's `inner`). Meaningful for finite `G`
(`finsum` is `0` for infinite support). -/
noncomputable def l2Inner (f h : G → ℂ) : ℂ := ∑ᶠ x, f x * (starRingEnd ℂ) (h x)

theorem l2Inner_eq_sum [Fintype G] (f h : G → ℂ) :
    l2Inner f h = ∑ x, f x * (starRingEnd ℂ) (h x) := by
  rw [l2Inner, finsum_eq_sum_of_fintype]

/-- Paper: Appendix, p. 53. The second eigenvalue $\lambda_1'(G, S)$ of the Markov operator
$T_{G,S}$ of a finite group, defined variationally:
$\lambda_1'(G,S) = \sup\{\operatorname{Re}\langle T_{G,S} f, f\rangle : \|f\|_2 = 1,\ f \perp 1\}$.
For symmetric `S` this is the second largest eigenvalue counted with multiplicity
(`exists_eigenfunction_lambda1`, `eigenvalue_le_lambda1`).
Convention: for the trivial group the set is empty and the value is `sSup ∅ = 0`. -/
@[expose] noncomputable def lambda1 (G : Type*) [Group G] [Finite G] (S : Finset G) : ℝ :=
  sSup {r : ℝ | ∃ f : G → ℂ, l2Inner f f = 1 ∧ l2Inner f 1 = 0 ∧
    r = (l2Inner (markovOp S f) f).re}

/-- Sanity: $\lambda_1'(G, S) \le 1$ ($T_{G,S}$ is a contraction on $L^2(G)$). -/
theorem lambda1_le_one [Finite G] (S : Finset G) : lambda1 G S ≤ 1 := by
  sorry

/-- Non-vacuity witness: for $G = \mathbb{Z}/2$ (written multiplicatively) and `S` the
generator, $T_{G,S} f(g) = f(g+1)$, whose eigenvalue on the sign character is `-1`; so
$\lambda_1' = -1$ (neither `0` nor `1`). -/
theorem lambda1_zmod_two :
    lambda1 (Multiplicative (ZMod 2)) {Multiplicative.ofAdd 1} = -1 := by
  sorry

/-- Paper: Appendix, p. 53 (eigenvalues $\lambda_n' \le \dots \le \lambda_1' \le \lambda_0' = 1$).
For symmetric `S` and nontrivial finite `G`, $\lambda_1'(G,S)$ is an eigenvalue of $T_{G,S}$
with a unit eigenfunction orthogonal to the constants. -/
theorem exists_eigenfunction_lambda1 [Finite G] [Nontrivial G] (S : Finset G)
    (hS : ∀ s ∈ S, s⁻¹ ∈ S) :
    ∃ f : G → ℂ, l2Inner f f = 1 ∧ l2Inner f 1 = 0 ∧
      markovOp S f = ((lambda1 G S : ℝ) : ℂ) • f := by
  sorry

/-- Paper: Appendix, p. 53. For symmetric `S`, every eigenvalue of $T_{G,S}$ with an
eigenfunction orthogonal to the constants is real and at most $\lambda_1'(G,S)$. Together with
`exists_eigenfunction_lambda1`, $\lambda_1'(G,S)$ is the second largest eigenvalue of
$T_{G,S}$ counted with multiplicity. -/
theorem eigenvalue_le_lambda1 [Finite G] (S : Finset G) (hS : ∀ s ∈ S, s⁻¹ ∈ S)
    (μ : ℂ) (f : G → ℂ) (hf : f ≠ 0) (horth : l2Inner f 1 = 0)
    (heig : markovOp S f = μ • f) :
    μ.im = 0 ∧ μ.re ≤ lambda1 G S := by
  sorry

end Markov

/-- Pointwise upper bound on the Rayleigh quotient of $T_{G,S}$ (ensures the set in `lambda1`
is bounded above, so `sSup` does not degenerate to `0` by unboundedness). -/
theorem rayleigh_bound {G : Type*} [Group G] [Finite G]
    (S : Finset G) (f : G → ℂ) (hf : l2Inner f f = 1) :
    (l2Inner (markovOp S f) f).re ≤ 1 := by
  sorry

/-- Joint-hypothesis witness for `eigenvalue_le_lambda1` and `lambda1_zmod_two`: on
$G = \mathbb{Z}/2$ with generator $s$, the normalized sign function $f(1) = (1+i)/2$,
$f(s) = -f(1)$ is non-constant, nonzero, unit norm, orthogonal to `1`, and has eigenvalue `-1`. -/
theorem sign_witness :
    let G := Multiplicative (ZMod 2)
    let s : G := Multiplicative.ofAdd 1
    ∃ f : G → ℂ, f 1 ≠ f s ∧ f ≠ 0 ∧ l2Inner f f = 1 ∧
      l2Inner f 1 = 0 ∧ markovOp {s} f = (-1 : ℂ) • f := by
  sorry

/-! ### 5. Lemma A.2 (Theorem A.1: Forward proof in `Apollonian.Appendixc`) -/

/-- Paper: Appendix, Lemma A.2, p. 54.
Let `G` be a finite group, `S ⊆ G` a finite symmetric generating set, and `G₁, …, G_k`
(`k ≥ 1`) subgroups with $G = G_1 \cdots G_k$ (every `g` is a product `g₁ ⋯ g_k`, `gᵢ ∈ Gᵢ`).
Then
$1 - \lambda_1'(G, S) \ge \min_{1 \le i \le k} \frac{|S \cap G_i|}{|S|} \cdot
  \frac{1 - \lambda_1'(G_i, S \cap G_i)}{2k^2}$.
Deviation: A-3. When `S ∩ Gᵢ` is empty (which can happen e.g. for trivial `G` with `S = ∅` or
$C_2^2$ with $S = \{a, a+b\}$), the weight is explicitly set to `0` so no `0 / 0` occurs; for the
one-point group `lambda1 = sSup ∅ = 0`. -/
theorem lemmaA2 {G : Type*} [Group G] [Finite G] (S : Finset G) (hSsymm : ∀ s ∈ S, s⁻¹ ∈ S)
    (hSgen : Subgroup.closure (S : Set G) = ⊤) {k : ℕ} (hk : 0 < k) (H : Fin k → Subgroup G)
    (hprod : ∀ g : G, ∃ x : Fin k → G, (∀ i, x i ∈ H i) ∧ g = (List.ofFn x).prod) :
    (⨅ i : Fin k, let D := finsetInter S (H i)
      if D.card = 0 then (0 : ℝ) else
        (D.card : ℝ) / S.card * ((1 - lambda1 (H i) D) / (2 * (k : ℝ) ^ 2))) ≤
      1 - lambda1 G S := by
  sorry

/-- Non-vacuity witness for the joint hypotheses of `lemmaA2`: they hold for
$G = \mathbb{Z}/2$, `S` = the generator, `k = 1`, `G₁ = G`. -/
theorem lemmaA2_hypotheses_nonvacuous :
    let G := Multiplicative (ZMod 2)
    let S : Finset G := {Multiplicative.ofAdd 1}
    (∀ s ∈ S, s⁻¹ ∈ S) ∧ Subgroup.closure (S : Set G) = ⊤ ∧
      ∀ g : G, ∃ x : Fin 1 → G, (∀ i, x i ∈ (fun _ => (⊤ : Subgroup G)) i) ∧
        g = (List.ofFn x).prod := by
  refine ⟨by decide, ?_, fun g => ⟨fun _ => g, fun _ => Subgroup.mem_top _, by simp⟩⟩
  refine eq_top_iff.2 fun g _ => ?_
  rcases (show ∀ x : Multiplicative (ZMod 2), x = 1 ∨ x = Multiplicative.ofAdd 1 by decide) g
    with rfl | rfl
  · exact Subgroup.one_mem _
  · exact Subgroup.subset_closure (by simp)

end Appendix

end Apollonian
