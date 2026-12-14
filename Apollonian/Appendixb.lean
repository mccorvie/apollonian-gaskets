module

public import Apollonian.Appendix
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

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

section PrivateHelpers

private lemma l2Inner_add_left [Fintype G] (f₁ f₂ h : G → ℂ) :
    l2Inner (f₁ + f₂) h = l2Inner f₁ h + l2Inner f₂ h := by
  simp only [l2Inner_eq_sum, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private lemma l2Inner_sub_left [Fintype G] (f₁ f₂ h : G → ℂ) :
    l2Inner (f₁ - f₂) h = l2Inner f₁ h - l2Inner f₂ h := by
  simp only [l2Inner_eq_sum, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

private lemma l2Inner_smul_left [Fintype G] (c : ℂ) (f h : G → ℂ) :
    l2Inner (c • f) h = c * l2Inner f h := by
  simp only [l2Inner_eq_sum, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

private lemma l2Inner_add_right [Fintype G] (f h₁ h₂ : G → ℂ) :
    l2Inner f (h₁ + h₂) = l2Inner f h₁ + l2Inner f h₂ := by
  simp only [l2Inner_eq_sum, Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]

private lemma l2Inner_sub_right [Fintype G] (f h₁ h₂ : G → ℂ) :
    l2Inner f (h₁ - h₂) = l2Inner f h₁ - l2Inner f h₂ := by
  simp only [l2Inner_eq_sum, Pi.sub_apply, map_sub, mul_sub, Finset.sum_sub_distrib]

private lemma l2Inner_smul_right [Fintype G] (c : ℂ) (f h : G → ℂ) :
    l2Inner f (c • h) = (starRingEnd ℂ) c * l2Inner f h := by
  simp only [l2Inner_eq_sum, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

private lemma l2Inner_zero_left [Fintype G] (h : G → ℂ) : l2Inner (0 : G → ℂ) h = 0 := by
  simp only [l2Inner_eq_sum, Pi.zero_apply, zero_mul, Finset.sum_const_zero]

private lemma l2Inner_zero_right [Fintype G] (f : G → ℂ) : l2Inner f (0 : G → ℂ) = 0 := by
  simp only [l2Inner_eq_sum, Pi.zero_apply, map_zero, mul_zero, Finset.sum_const_zero]

private lemma l2Inner_conj_symm [Fintype G] (f h : G → ℂ) :
    l2Inner h f = (starRingEnd ℂ) (l2Inner f h) := by
  simp only [l2Inner_eq_sum, map_sum, map_mul, RingHomCompTriple.comp_apply,
    RingHom.id_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mul_comm]

private lemma l2Inner_self_eq_sum_normSq [Fintype G] (f : G → ℂ) :
    l2Inner f f = ∑ x, (Complex.normSq (f x) : ℂ) := by
  simp only [l2Inner_eq_sum, Complex.mul_conj]

private lemma l2Inner_self_re [Fintype G] (f : G → ℂ) :
    (l2Inner f f).re = ∑ x, Complex.normSq (f x) := by
  rw [l2Inner_self_eq_sum_normSq, Complex.re_sum]
  simp only [Complex.ofReal_re]

private lemma l2Inner_self_im [Fintype G] (f : G → ℂ) :
    (l2Inner f f).im = 0 := by
  rw [l2Inner_self_eq_sum_normSq, Complex.im_sum]
  simp only [Complex.ofReal_im, Finset.sum_const_zero]

private lemma l2Inner_self_eq_ofReal [Fintype G] (f : G → ℂ) :
    l2Inner f f = ((l2Inner f f).re : ℂ) := by
  apply Complex.ext
  · simp only [Complex.ofReal_re]
  · simp only [l2Inner_self_im, Complex.ofReal_im]

private lemma l2Inner_self_re_nonneg [Fintype G] (f : G → ℂ) :
    0 ≤ (l2Inner f f).re := by
  rw [l2Inner_self_re]
  exact Finset.sum_nonneg fun x _ => Complex.normSq_nonneg _

private lemma l2Inner_self_eq_zero_iff [Fintype G] (f : G → ℂ) :
    l2Inner f f = 0 ↔ f = 0 := by
  constructor
  · intro h
    have hre : ∑ x : G, Complex.normSq (f x) = 0 := by
      rw [← l2Inner_self_re, h, Complex.zero_re]
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun x _ => Complex.normSq_nonneg _)] at hre
    funext x
    exact Complex.normSq_eq_zero.mp (hre x (Finset.mem_univ x))
  · rintro rfl
    exact l2Inner_zero_left 0

private lemma l2Inner_self_re_pos [Fintype G] {f : G → ℂ} (hf : f ≠ 0) :
    0 < (l2Inner f f).re := by
  rcases lt_or_eq_of_le (l2Inner_self_re_nonneg f) with h | h
  · exact h
  · exfalso
    apply hf
    rw [← l2Inner_self_eq_zero_iff, l2Inner_self_eq_ofReal, ← h, Complex.ofReal_zero]

private lemma l2Inner_mulLeft_eq [Fintype G] (γ : G) (f h : G → ℂ) :
    l2Inner (fun x => f (γ * x)) (fun x => h (γ * x)) = l2Inner f h := by
  simp only [l2Inner_eq_sum]
  exact Fintype.sum_equiv (Equiv.mulLeft γ) _ _ (fun _ => rfl)

private lemma normSq_sub_eq (a b : ℂ) :
    Complex.normSq (a - b) =
      Complex.normSq a + Complex.normSq b - 2 * (a * (starRingEnd ℂ) b).re := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.conj_re, Complex.conj_im]
  ring

private lemma re_l2Inner_mulLeft_le [Fintype G] (γ : G) (f : G → ℂ) :
    (l2Inner (fun x => f (γ * x)) f).re ≤ (l2Inner f f).re := by
  have hnn : 0 ≤ ∑ x : G, Complex.normSq (f (γ * x) - f x) :=
    Finset.sum_nonneg fun x _ => Complex.normSq_nonneg _
  have hexp : ∑ x : G, Complex.normSq (f (γ * x) - f x) =
      2 * (l2Inner f f).re - 2 * (l2Inner (fun x => f (γ * x)) f).re := by
    have h1 : ∑ x : G, Complex.normSq (f (γ * x)) = (l2Inner f f).re := by
      rw [← l2Inner_self_re (fun x => f (γ * x)), l2Inner_mulLeft_eq]
    have h2 : ∑ x : G, (f (γ * x) * (starRingEnd ℂ) (f x)).re =
        (l2Inner (fun x => f (γ * x)) f).re := by
      rw [l2Inner_eq_sum, Complex.re_sum]
    simp only [normSq_sub_eq, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [h1, ← l2Inner_self_re f, h2]
    ring
  linarith

private lemma l2Inner_markovOp_left [Fintype G] (S : Finset G) (f h : G → ℂ) :
    l2Inner (markovOp S f) h =
      (S.card : ℂ)⁻¹ * ∑ γ ∈ S, l2Inner (fun x => f (γ * x)) h := by
  simp only [l2Inner_eq_sum, markovOp_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

private lemma re_l2Inner_markovOp_self [Fintype G] (S : Finset G) (f : G → ℂ) :
    (l2Inner (markovOp S f) f).re =
      (S.card : ℝ)⁻¹ * ∑ γ ∈ S, (l2Inner (fun x => f (γ * x)) f).re := by
  rw [l2Inner_markovOp_left]
  have hcast : (S.card : ℂ)⁻¹ = (((S.card : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [Complex.ofReal_inv, Complex.ofReal_natCast]
  rw [hcast, Complex.re_ofReal_mul, Complex.re_sum]

private lemma l2Inner_markovOp_selfAdjoint [Fintype G] (S : Finset G)
    (hS : ∀ s ∈ S, s⁻¹ ∈ S) (f h : G → ℂ) :
    l2Inner (markovOp S f) h = l2Inner f (markovOp S h) := by
  rw [l2Inner_markovOp_left]
  have hr : l2Inner f (markovOp S h) =
      (S.card : ℂ)⁻¹ * ∑ γ ∈ S, l2Inner f (fun x => h (γ * x)) := by
    rw [l2Inner_conj_symm, l2Inner_markovOp_left, map_mul, map_inv₀, map_natCast, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [← l2Inner_conj_symm]
  rw [hr]
  congr 1
  refine Finset.sum_bij (fun γ _ => γ⁻¹) (fun γ hγ => hS γ hγ)
    (fun a _ b _ hab => inv_injective hab)
    (fun γ hγ => ⟨γ⁻¹, hS γ hγ, inv_inv γ⟩) (fun γ _ => ?_)
  have heq := l2Inner_mulLeft_eq γ⁻¹ (fun x => f (γ * x)) h
  simpa only [mul_inv_cancel_left] using heq.symm

private lemma l2Inner_markovOp_one_eq_zero [Fintype G] (S : Finset G) {f : G → ℂ}
    (hf : l2Inner f 1 = 0) : l2Inner (markovOp S f) 1 = 0 := by
  rw [l2Inner_markovOp_left]
  have hterm : ∀ γ ∈ S, l2Inner (fun x => f (γ * x)) (1 : G → ℂ) = 0 := fun γ _ => by
    have h1 : (fun x : G => (1 : G → ℂ) (γ * x)) = (1 : G → ℂ) := rfl
    rw [← h1, l2Inner_mulLeft_eq, hf]
  rw [Finset.sum_eq_zero hterm, mul_zero]

private lemma rayleigh_bound_aux [Finite G] (S : Finset G) (f : G → ℂ) (hf : l2Inner f f = 1) :
    (l2Inner (markovOp S f) f).re ≤ 1 := by
  have : Fintype G := Fintype.ofFinite G
  rw [re_l2Inner_markovOp_self]
  by_cases hS : S.card = 0
  · simp [hS]
  · have hcard : (0 : ℝ) < S.card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS)
    have hsum : ∑ γ ∈ S, (l2Inner (fun x => f (γ * x)) f).re ≤ S.card := by
      calc ∑ γ ∈ S, (l2Inner (fun x => f (γ * x)) f).re
          ≤ ∑ _γ ∈ S, (l2Inner f f).re := Finset.sum_le_sum fun γ _ => re_l2Inner_mulLeft_le γ f
        _ = (S.card : ℝ) * 1 := by rw [hf, Complex.one_re, Finset.sum_const, nsmul_eq_mul]
        _ = S.card := mul_one _
    calc (S.card : ℝ)⁻¹ * ∑ γ ∈ S, (l2Inner (fun x => f (γ * x)) f).re
        ≤ (S.card : ℝ)⁻¹ * S.card :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hcard.le)
      _ = 1 := inv_mul_cancel₀ hcard.ne'

private lemma rayleigh_bddAbove [Finite G] (S : Finset G) :
    BddAbove {r : ℝ | ∃ f : G → ℂ, l2Inner f f = 1 ∧ l2Inner f 1 = 0 ∧
      r = (l2Inner (markovOp S f) f).re} :=
  ⟨1, fun _ ⟨f, hf, _, hr⟩ => hr ▸ rayleigh_bound_aux S f hf⟩

private lemma re_l2Inner_markovOp_le_lambda1 [Finite G] (S : Finset G) (f : G → ℂ)
    (horth : l2Inner f 1 = 0) :
    (l2Inner (markovOp S f) f).re ≤ lambda1 G S * (l2Inner f f).re := by
  have : Fintype G := Fintype.ofFinite G
  by_cases hf : f = 0
  · subst hf
    simp only [map_zero, l2Inner_zero_left, Complex.zero_re, mul_zero, le_refl]
  · have hpos : 0 < (l2Inner f f).re := l2Inner_self_re_pos hf
    set c : ℝ := Real.sqrt (l2Inner f f).re
    have hcpos : 0 < c := Real.sqrt_pos.mpr hpos
    have hcsq : c ^ 2 = (l2Inner f f).re := Real.sq_sqrt hpos.le
    set g : G → ℂ := ((c⁻¹ : ℝ) : ℂ) • f
    have hg_norm : l2Inner g g = 1 := by
      simp only [g, l2Inner_smul_left, l2Inner_smul_right, Complex.conj_ofReal]
      rw [l2Inner_self_eq_ofReal f, ← hcsq]
      push_cast
      field_simp [hcpos.ne']
    have hg_orth : l2Inner g 1 = 0 := by
      simp only [g, l2Inner_smul_left, horth, mul_zero]
    have hg_le : (l2Inner (markovOp S g) g).re ≤ lambda1 G S :=
      le_csSup (rayleigh_bddAbove S) ⟨g, hg_norm, hg_orth, rfl⟩
    have hg_eq : (l2Inner (markovOp S g) g).re =
        (l2Inner f f).re⁻¹ * (l2Inner (markovOp S f) f).re := by
      simp only [g, map_smul, l2Inner_smul_left, l2Inner_smul_right, Complex.conj_ofReal]
      rw [← mul_assoc]
      have hcc : ((c⁻¹ : ℝ) : ℂ) * ((c⁻¹ : ℝ) : ℂ) = (((l2Inner f f).re⁻¹ : ℝ) : ℂ) := by
        rw [← hcsq]
        push_cast
        ring
      rw [hcc, Complex.re_ofReal_mul]
    rw [hg_eq] at hg_le
    calc (l2Inner (markovOp S f) f).re
        = (l2Inner f f).re * ((l2Inner f f).re⁻¹ * (l2Inner (markovOp S f) f).re) := by
          field_simp [hpos.ne']
      _ ≤ (l2Inner f f).re * lambda1 G S := mul_le_mul_of_nonneg_left hg_le hpos.le
      _ = lambda1 G S * (l2Inner f f).re := mul_comm _ _

private lemma sign_witness_aux :
    let G := Multiplicative (ZMod 2)
    let s : G := Multiplicative.ofAdd 1
    ∃ f : G → ℂ, f 1 ≠ f s ∧ f ≠ 0 ∧ l2Inner f f = 1 ∧
      l2Inner f 1 = 0 ∧ markovOp {s} f = (-1 : ℂ) • f := by
  let G := Multiplicative (ZMod 2)
  let s : G := Multiplicative.ofAdd 1
  have h1s : (1 : G) ≠ s := by decide
  have huniv : (Finset.univ : Finset G) = {1, s} := by decide
  have hss : s * s = 1 := by decide
  let c : ℂ := (1 + Complex.I) / 2
  let f : G → ℂ := fun x => if x = 1 then c else -c
  have hf1 : f 1 = c := by simp [f]
  have hfs : f s = -c := by simp [f, h1s.symm]
  have hc_ne : c ≠ 0 := by
    intro hc0
    have hre := congrArg Complex.re hc0
    norm_num [c] at hre
  refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hf1, hfs]
    intro heq
    apply hc_ne
    have h2 : (2 : ℂ) * c = 0 := by linear_combination heq
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  · intro hf0
    apply hc_ne
    rw [← hf1, hf0, Pi.zero_apply]
  · rw [l2Inner_eq_sum, huniv, Finset.sum_pair h1s, hf1, hfs]
    simp only [c, map_neg, map_div₀, map_add, map_one, Complex.conj_I, map_ofNat]
    ring_nf
    rw [Complex.I_sq]
    ring
  · rw [l2Inner_eq_sum, huniv, Finset.sum_pair h1s, hf1, hfs]
    simp
  · funext g
    rw [markovOp_apply]
    simp only [Finset.card_singleton, Nat.cast_one, inv_one, one_mul, Finset.sum_singleton,
      Pi.smul_apply, smul_eq_mul, neg_mul, one_mul]
    rcases (show ∀ x : G, x = 1 ∨ x = s by decide) g with rfl | rfl
    · rw [mul_one, hfs, hf1]
    · rw [hss, hf1, hfs, neg_neg]

end PrivateHelpers

/-- Sanity: $\lambda_1'(G, S) \le 1$ ($T_{G,S}$ is a contraction on $L^2(G)$). -/
theorem lambda1_le_one [Finite G] (S : Finset G) : lambda1 G S ≤ 1 := by
  exact Real.sSup_le (fun _ ⟨f, hf, _, hr⟩ => hr ▸ rayleigh_bound_aux S f hf) zero_le_one

/-- Non-vacuity witness: for $G = \mathbb{Z}/2$ (written multiplicatively) and `S` the
generator, $T_{G,S} f(g) = f(g+1)$, whose eigenvalue on the sign character is `-1`; so
$\lambda_1' = -1$ (neither `0` nor `1`). -/
theorem lambda1_zmod_two :
    lambda1 (Multiplicative (ZMod 2)) {Multiplicative.ofAdd 1} = -1 := by
  let G := Multiplicative (ZMod 2)
  let s : G := Multiplicative.ofAdd 1
  have h1s : (1 : G) ≠ s := by decide
  have huniv : (Finset.univ : Finset G) = {1, s} := by decide
  have hss : s * s = 1 := by decide
  have hset : {r : ℝ | ∃ f : G → ℂ, l2Inner f f = 1 ∧ l2Inner f 1 = 0 ∧
      r = (l2Inner (markovOp {s} f) f).re} = {-1} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨f, hf1, hf0, rfl⟩
      have hsum : f 1 + f s = 0 := by
        simpa only [l2Inner_eq_sum, huniv, Finset.sum_pair h1s, Pi.one_apply, map_one,
          mul_one] using hf0
      have hfs : f s = -f 1 := eq_neg_of_add_eq_zero_right hsum
      have heig : markovOp {s} f = (-1 : ℂ) • f := by
        funext g
        rw [markovOp_apply]
        simp only [Finset.card_singleton, Nat.cast_one, inv_one, one_mul, Finset.sum_singleton,
          Pi.smul_apply, smul_eq_mul, neg_mul, one_mul]
        rcases (show ∀ x : G, x = 1 ∨ x = s by decide) g with rfl | rfl
        · rw [mul_one, hfs]
        · rw [hss, hfs, neg_neg]
      rw [heig, l2Inner_smul_left, hf1, mul_one]
      norm_num
    · rintro rfl
      obtain ⟨f, _, _, hf1, hf0, heig⟩ := sign_witness_aux
      refine ⟨f, hf1, hf0, ?_⟩
      rw [heig, l2Inner_smul_left, hf1, mul_one]
      norm_num
  rw [lambda1, hset, csSup_singleton]

/-- Paper: Appendix, p. 53 (eigenvalues $\lambda_n' \le \dots \le \lambda_1' \le \lambda_0' = 1$).
For symmetric `S` and nontrivial finite `G`, $\lambda_1'(G,S)$ is an eigenvalue of $T_{G,S}$
with a unit eigenfunction orthogonal to the constants. -/
theorem exists_eigenfunction_lambda1 [Finite G] [Nontrivial G] (S : Finset G)
    (hS : ∀ s ∈ S, s⁻¹ ∈ S) :
    ∃ f : G → ℂ, l2Inner f f = 1 ∧ l2Inner f 1 = 0 ∧
      markovOp S f = ((lambda1 G S : ℝ) : ℂ) • f := by
  have : Fintype G := Fintype.ofFinite G
  let e : EuclideanSpace ℂ G ≃ₗ[ℂ] (G → ℂ) := WithLp.linearEquiv 2 ℂ (G → ℂ)
  have hinner_eq : ∀ x y : EuclideanSpace ℂ G, inner ℂ x y = l2Inner (e y) (e x) := fun x y => by
    rw [PiLp.inner_apply, l2Inner_eq_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [RCLike.inner_apply]
    rfl
  let T : EuclideanSpace ℂ G →ₗ[ℂ] EuclideanSpace ℂ G :=
    e.symm.toLinearMap.comp ((markovOp S).comp e.toLinearMap)
  have heT : ∀ x : EuclideanSpace ℂ G, e (T x) = markovOp S (e x) := fun x => by
    simp only [T, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
  have hTsym : T.IsSymmetric := fun x y => by
    rw [hinner_eq, hinner_eq, heT, heT, l2Inner_markovOp_selfAdjoint S hS]
  let oneVec : EuclideanSpace ℂ G := e.symm (1 : G → ℂ)
  let W : Submodule ℂ (EuclideanSpace ℂ G) := (Submodule.span ℂ {oneVec})ᗮ
  have hmemW : ∀ x : EuclideanSpace ℂ G, x ∈ W ↔ l2Inner (e x) 1 = 0 := fun x => by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, hinner_eq]
    simp only [oneVec, LinearEquiv.apply_symm_apply]
  have hWinv : ∀ x ∈ W, T x ∈ W := fun x hx => by
    rw [hmemW] at hx ⊢
    rw [heT]
    exact l2Inner_markovOp_one_eq_zero S hx
  let TW : W →ₗ[ℂ] W := T.restrict hWinv
  have hTWsym : TW.IsSymmetric := fun x y => hTsym x.1 y.1
  have hn_pos : 0 < Module.finrank ℂ W := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℂ {oneVec})
    have hE : Module.finrank ℂ (EuclideanSpace ℂ G) = Fintype.card G := finrank_euclideanSpace
    have h1 : Module.finrank ℂ (Submodule.span ℂ {oneVec}) ≤ 1 := by
      simpa only [Set.toFinset_singleton, Finset.card_singleton] using
        finrank_span_le_card ({oneVec} : Set (EuclideanSpace ℂ G))
    have hcard : 1 < Fintype.card G := Fintype.one_lt_card
    dsimp only [W]
    omega
  let n : ℕ := Module.finrank ℂ W
  let b : OrthonormalBasis (Fin n) ℂ W := hTWsym.eigenvectorBasis rfl
  let ev : Fin n → ℝ := hTWsym.eigenvalues rfl
  let i0 : Fin n := ⟨0, hn_pos⟩
  let v0 : W := b i0
  let f0 : G → ℂ := e v0.1
  have hf0_norm : l2Inner f0 f0 = 1 := by
    have h1 : ‖v0‖ = 1 := b.norm_eq_one i0
    calc l2Inner f0 f0
        = inner ℂ v0.1 v0.1 := (hinner_eq v0.1 v0.1).symm
      _ = inner ℂ v0 v0 := rfl
      _ = (‖v0‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K v0
      _ = 1 := by rw [h1]; norm_num
  have hf0_orth : l2Inner f0 1 = 0 := (hmemW v0.1).mp v0.2
  have hf0_eig : markovOp S f0 = ((ev i0 : ℝ) : ℂ) • f0 := by
    have hTWv0 : TW v0 = ((ev i0 : ℝ) : ℂ) • v0 := hTWsym.apply_eigenvectorBasis rfl i0
    have hTv0 : T v0.1 = ((ev i0 : ℝ) : ℂ) • v0.1 := congrArg Subtype.val hTWv0
    calc markovOp S f0
        = e (T v0.1) := (heT v0.1).symm
      _ = e (((ev i0 : ℝ) : ℂ) • v0.1) := by rw [hTv0]
      _ = ((ev i0 : ℝ) : ℂ) • f0 := map_smul e _ _
  have hev_mem : ev i0 ∈ {r : ℝ | ∃ f : G → ℂ, l2Inner f f = 1 ∧ l2Inner f 1 = 0 ∧
      r = (l2Inner (markovOp S f) f).re} := by
    refine ⟨f0, hf0_norm, hf0_orth, ?_⟩
    rw [hf0_eig, l2Inner_smul_left, hf0_norm, mul_one, Complex.ofReal_re]
  have hlam_eq : lambda1 G S = ev i0 := by
    apply le_antisymm
    · refine csSup_le ⟨ev i0, hev_mem⟩ ?_
      rintro r ⟨f, hf1, hf0, rfl⟩
      let x : W := ⟨e.symm f, (hmemW (e.symm f)).mpr (by simpa only [LinearEquiv.apply_symm_apply] using hf0)⟩
      have hx_norm : ‖x‖ ^ 2 = 1 := by
        have hsq : ((‖x‖ : ℂ) ^ 2) = 1 := by
          calc ((‖x‖ : ℂ) ^ 2)
              = inner ℂ x x := (inner_self_eq_norm_sq_to_K x).symm
            _ = inner ℂ x.1 x.1 := rfl
            _ = l2Inner (e x.1) (e x.1) := hinner_eq x.1 x.1
            _ = l2Inner f f := by simp only [x, LinearEquiv.apply_symm_apply]
            _ = 1 := hf1
        have hre := congrArg Complex.re hsq
        norm_cast at hre
      have hTWx : TW x = ∑ i : Fin n, (b.repr x i * (ev i : ℂ)) • b i := by
        conv_lhs => rw [← b.sum_repr' x]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, hTWsym.apply_eigenvectorBasis rfl i, smul_smul, ← b.repr_apply_apply x i]
        rfl
      have hre_inner : (inner ℂ x (TW x)).re = ∑ i : Fin n, ev i * ‖b.repr x i‖ ^ 2 := by
        rw [hTWx, inner_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [inner_smul_right, ← inner_conj_symm x (b i), ← b.repr_apply_apply x i]
        have hmul : b.repr x i * (ev i : ℂ) * (starRingEnd ℂ) (b.repr x i) =
            (ev i : ℂ) * (Complex.normSq (b.repr x i) : ℂ) := by
          rw [← Complex.mul_conj]
          ring
        rw [hmul, Complex.re_ofReal_mul, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      have hray : (l2Inner (markovOp S f) f).re = (inner ℂ x (TW x)).re := by
        have h1 : inner ℂ x (TW x) = l2Inner (e (T x.1)) (e x.1) := hinner_eq x.1 (T x.1)
        rw [h1, heT]
        simp only [x, LinearEquiv.apply_symm_apply]
      have hsum_sq : ∑ i : Fin n, ‖b.repr x i‖ ^ 2 = 1 := by
        simpa only [b.repr_apply_apply, hx_norm] using b.sum_sq_norm_inner_right x
      rw [hray, hre_inner]
      calc ∑ i : Fin n, ev i * ‖b.repr x i‖ ^ 2
          ≤ ∑ i : Fin n, ev i0 * ‖b.repr x i‖ ^ 2 := by
            refine Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            exact hTWsym.eigenvalues_antitone rfl (Fin.mk_le_mk.mpr (Nat.zero_le i.val))
        _ = ev i0 * ∑ i : Fin n, ‖b.repr x i‖ ^ 2 := (Finset.mul_sum _ _ _).symm
        _ = ev i0 := by rw [hsum_sq, mul_one]
    · exact le_csSup (rayleigh_bddAbove S) hev_mem
  exact ⟨f0, hf0_norm, hf0_orth, hlam_eq ▸ hf0_eig⟩

/-- Paper: Appendix, p. 53. For symmetric `S`, every eigenvalue of $T_{G,S}$ with an
eigenfunction orthogonal to the constants is real and at most $\lambda_1'(G,S)$. Together with
`exists_eigenfunction_lambda1`, $\lambda_1'(G,S)$ is the second largest eigenvalue of
$T_{G,S}$ counted with multiplicity. -/
theorem eigenvalue_le_lambda1 [Finite G] (S : Finset G) (hS : ∀ s ∈ S, s⁻¹ ∈ S)
    (μ : ℂ) (f : G → ℂ) (hf : f ≠ 0) (horth : l2Inner f 1 = 0)
    (heig : markovOp S f = μ • f) :
    μ.im = 0 ∧ μ.re ≤ lambda1 G S := by
  have : Fintype G := Fintype.ofFinite G
  have hpos : 0 < (l2Inner f f).re := l2Inner_self_re_pos hf
  have hne : l2Inner f f ≠ 0 := (l2Inner_self_eq_zero_iff f).not.mpr hf
  have hconj : μ * l2Inner f f = (starRingEnd ℂ) μ * l2Inner f f := by
    calc μ * l2Inner f f
        = l2Inner (μ • f) f := (l2Inner_smul_left μ f f).symm
      _ = l2Inner (markovOp S f) f := by rw [heig]
      _ = l2Inner f (markovOp S f) := l2Inner_markovOp_selfAdjoint S hS f f
      _ = l2Inner f (μ • f) := by rw [heig]
      _ = (starRingEnd ℂ) μ * l2Inner f f := l2Inner_smul_right μ f f
  have hμconj : μ = (starRingEnd ℂ) μ := mul_right_cancel₀ hne hconj
  have him : μ.im = 0 := by
    have h := congrArg Complex.im hμconj
    simp only [Complex.conj_im] at h
    linarith
  refine ⟨him, ?_⟩
  have hle := re_l2Inner_markovOp_le_lambda1 S f horth
  rw [heig, l2Inner_smul_left, l2Inner_self_eq_ofReal f] at hle
  have hre : (μ * ((l2Inner f f).re : ℂ)).re = μ.re * (l2Inner f f).re := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rw [hre] at hle
  exact le_of_mul_le_mul_right hle hpos

end Markov

/-- Pointwise upper bound on the Rayleigh quotient of $T_{G,S}$ (ensures the set in `lambda1`
is bounded above, so `sSup` does not degenerate to `0` by unboundedness). -/
theorem rayleigh_bound {G : Type*} [Group G] [Finite G]
    (S : Finset G) (f : G → ℂ) (hf : l2Inner f f = 1) :
    (l2Inner (markovOp S f) f).re ≤ 1 :=
  rayleigh_bound_aux S f hf

/-- Joint-hypothesis witness for `eigenvalue_le_lambda1` and `lambda1_zmod_two`: on
$G = \mathbb{Z}/2$ with generator $s$, the normalized sign function $f(1) = (1+i)/2$,
$f(s) = -f(1)$ is non-constant, nonzero, unit norm, orthogonal to `1`, and has eigenvalue `-1`. -/
theorem sign_witness :
    let G := Multiplicative (ZMod 2)
    let s : G := Multiplicative.ofAdd 1
    ∃ f : G → ℂ, f 1 ≠ f s ∧ f ≠ 0 ∧ l2Inner f f = 1 ∧
      l2Inner f 1 = 0 ∧ markovOp {s} f = (-1 : ℂ) • f :=
  sign_witness_aux

/-! ### 5. Lemma A.2 (Theorem A.1: Forward proof in `Apollonian.Appendixc`) -/

section LemmaA2Helpers

private lemma lambda1_of_subsingleton {G : Type*} [Group G] [Finite G] [Subsingleton G]
    (S : Finset G) : lambda1 G S = 0 := by
  have : Fintype G := Fintype.ofFinite G
  have hempty : {r : ℝ | ∃ f : G → ℂ, l2Inner f f = 1 ∧ l2Inner f 1 = 0 ∧
      r = (l2Inner (markovOp S f) f).re} = ∅ := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨f, hf1, hf0, -⟩
    have hf_zero : f = 0 := by
      have huniv : (Finset.univ : Finset G) = {1} := by
        ext x
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Subsingleton.elim x 1
      have h1 : f 1 = 0 := by
        simpa only [l2Inner_eq_sum, huniv, Finset.sum_singleton, Pi.one_apply, map_one,
          mul_one] using hf0
      funext x
      rw [Subsingleton.elim x 1, h1, Pi.zero_apply]
    rw [hf_zero, l2Inner_zero_left] at hf1
    exact zero_ne_one hf1
  rw [lambda1, hempty, Real.sSup_empty]

private def regRep {G : Type*} [Group G] (g : G) (f : G → ℂ) : G → ℂ :=
  fun x => f (g⁻¹ * x)

private lemma regRep_one {G : Type*} [Group G] (f : G → ℂ) : regRep (1 : G) f = f := by
  funext x
  simp only [regRep, inv_one, one_mul]

private lemma regRep_mul {G : Type*} [Group G] (a b : G) (f : G → ℂ) :
    regRep (a * b) f = regRep a (regRep b f) := by
  funext x
  simp only [regRep, mul_inv_rev, mul_assoc]

private lemma regRep_sub {G : Type*} [Group G] (g : G) (f₁ f₂ : G → ℂ) :
    regRep g (f₁ - f₂) = regRep g f₁ - regRep g f₂ := rfl

private lemma l2Inner_regRep_eq {G : Type*} [Group G] [Fintype G] (g : G) (f h : G → ℂ) :
    l2Inner (regRep g f) (regRep g h) = l2Inner f h :=
  l2Inner_mulLeft_eq g⁻¹ f h

private lemma norm_toLp_sq_eq {G : Type*} [Group G] [Fintype G] (f : G → ℂ) :
    ‖WithLp.toLp 2 f‖ ^ 2 = (l2Inner f f).re := by
  rw [PiLp.norm_sq_eq_of_L2, l2Inner_self_re]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Complex.normSq_eq_norm_sq]

private lemma norm_toLp_regRep_eq {G : Type*} [Group G] [Fintype G] (g : G) (f : G → ℂ) :
    ‖WithLp.toLp 2 (regRep g f)‖ = ‖WithLp.toLp 2 f‖ := by
  have hsq : ‖WithLp.toLp 2 (regRep g f)‖ ^ 2 = ‖WithLp.toLp 2 f‖ ^ 2 := by
    rw [norm_toLp_sq_eq, norm_toLp_sq_eq, l2Inner_regRep_eq]
  nlinarith [norm_nonneg (WithLp.toLp 2 (regRep g f)), norm_nonneg (WithLp.toLp 2 f)]

private lemma exists_regRep_re_le_zero {G : Type*} [Group G] [Fintype G] {f : G → ℂ}
    (hf1 : l2Inner f f = 1) (hf0 : l2Inner f 1 = 0) :
    ∃ g₀ : G, Real.sqrt 2 ≤ ‖WithLp.toLp 2 (f - regRep g₀ f)‖ := by
  have hsum : ∑ g : G, (l2Inner (regRep g f) f).re = 0 := by
    have hcsum : ∑ g : G, l2Inner (regRep g f) f = 0 := by
      simp only [l2Inner_eq_sum, regRep]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [← Finset.sum_mul]
      have hinner : ∑ g : G, f (g⁻¹ * x) = 0 := by
        have heq : ∑ g : G, f (g⁻¹ * x) = ∑ y : G, f y :=
          Fintype.sum_equiv ((Equiv.inv G).trans (Equiv.mulRight x)) _ _ (fun _ => rfl)
        rw [heq]
        simpa only [l2Inner_eq_sum, Pi.one_apply, map_one, mul_one] using hf0
      rw [hinner, zero_mul]
    rw [← Complex.re_sum, hcsum, Complex.zero_re]
  have hex : ∃ g₀ : G, (l2Inner (regRep g₀ f) f).re ≤ 0 := by
    by_contra hall
    push Not at hall
    have hpos : 0 < ∑ g : G, (l2Inner (regRep g f) f).re :=
      Finset.sum_pos (fun g _ => hall g) ⟨1, Finset.mem_univ 1⟩
    linarith
  obtain ⟨g₀, hg₀⟩ := hex
  refine ⟨g₀, ?_⟩
  have hsq : 2 ≤ ‖WithLp.toLp 2 (f - regRep g₀ f)‖ ^ 2 := by
    rw [norm_toLp_sq_eq, l2Inner_sub_left, l2Inner_sub_right, l2Inner_sub_right,
      l2Inner_regRep_eq, hf1]
    have hsym : (l2Inner f (regRep g₀ f)).re = (l2Inner (regRep g₀ f) f).re := by
      rw [l2Inner_conj_symm, Complex.conj_re]
    simp only [Complex.sub_re, Complex.one_re, hsym]
    linarith
  exact Real.sqrt_le_iff.mpr ⟨norm_nonneg _, hsq⟩

private lemma exists_step_ge_sqrt_two_div {G : Type*} [Group G] [Fintype G] {k : ℕ} (hk : 0 < k)
    (x : Fin k → G) (f : G → ℂ)
    (hge : Real.sqrt 2 ≤ ‖WithLp.toLp 2 (f - regRep (List.ofFn x).prod f)‖) :
    ∃ i : Fin k, Real.sqrt 2 / (k : ℝ) ≤ ‖WithLp.toLp 2 (f - regRep (x i) f)‖ := by
  let p : ℕ → G := fun j => ((List.ofFn x).take j).prod
  have hp0 : p 0 = 1 := by simp only [p, List.take_zero, List.prod_nil]
  have hpk : p k = (List.ofFn x).prod := by
    simp only [p]
    rw [List.take_of_length_le (by simp)]
  have hp_succ : ∀ i : Fin k, p (i.val + 1) = p i.val * x i := fun i => by
    have hlen : i.val < (List.ofFn x).length := by simp
    simp only [p]
    rw [List.take_succ_eq_append_getElem hlen, List.prod_append, List.prod_singleton,
      List.getElem_ofFn]
  let u : ℕ → EuclideanSpace ℂ G := fun j => WithLp.toLp 2 (regRep (p j) f)
  have htelesc : ∀ m : ℕ, ‖u 0 - u m‖ ≤ ∑ j ∈ Finset.range m, ‖u j - u (j + 1)‖ := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hsplit : u 0 - u (m + 1) = (u 0 - u m) + (u m - u (m + 1)) := by abel
      rw [hsplit]
      exact (norm_add_le _ _).trans (add_le_add ih le_rfl)
  have hsum_ge : Real.sqrt 2 ≤ ∑ i : Fin k, ‖WithLp.toLp 2 (f - regRep (x i) f)‖ := by
    have h0k : u 0 - u k = WithLp.toLp 2 (f - regRep (List.ofFn x).prod f) := by
      simp only [u, hp0, hpk, regRep_one]
      rfl
    have hstep : ∀ i : Fin k, ‖u i.val - u (i.val + 1)‖ =
        ‖WithLp.toLp 2 (f - regRep (x i) f)‖ := fun i => by
      have hdiff : u i.val - u (i.val + 1) =
          WithLp.toLp 2 (regRep (p i.val) (f - regRep (x i) f)) := by
        simp only [u, hp_succ i, regRep_mul, regRep_sub]
        rfl
      rw [hdiff, norm_toLp_regRep_eq]
    calc Real.sqrt 2
        ≤ ‖WithLp.toLp 2 (f - regRep (List.ofFn x).prod f)‖ := hge
      _ = ‖u 0 - u k‖ := by rw [h0k]
      _ ≤ ∑ j ∈ Finset.range k, ‖u j - u (j + 1)‖ := htelesc k
      _ = ∑ i : Fin k, ‖u i.val - u (i.val + 1)‖ := (Fin.sum_univ_eq_sum_range _ k).symm
      _ = ∑ i : Fin k, ‖WithLp.toLp 2 (f - regRep (x i) f)‖ :=
          Finset.sum_congr rfl fun i _ => hstep i
  by_contra hall
  push Not at hall
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hlt : ∑ i : Fin k, ‖WithLp.toLp 2 (f - regRep (x i) f)‖ <
      ∑ _i : Fin k, Real.sqrt 2 / (k : ℝ) :=
    Finset.sum_lt_sum_of_nonempty ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (fun i _ => hall i)
  have hconst : ∑ _i : Fin k, Real.sqrt 2 / (k : ℝ) = Real.sqrt 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hkpos.ne']
  linarith

private lemma subgroup_avg_bound {G : Type*} [Group G] [Fintype G] (K : Subgroup G)
    (S : Finset G) (hSsymm : ∀ s ∈ S, s⁻¹ ∈ S) (hDne : (finsetInter S K).card ≠ 0)
    (f₀ : G → ℂ) (hf₀ : l2Inner f₀ f₀ = 1) {g : G} (hgK : g ∈ K) {c : ℝ} (hc : 0 ≤ c)
    (hmove : c ≤ ‖WithLp.toLp 2 (f₀ - regRep g f₀)‖) :
    let D := finsetInter S K
    let D' := D.map ⟨Subtype.val, Subtype.val_injective⟩
    (1 - lambda1 K D) * (c ^ 2 / 4) ≤ 1 - (l2Inner (markovOp D' f₀) f₀).re := by
  have : Fintype K := Fintype.ofFinite K
  let D : Finset K := finsetInter S K
  let D' : Finset G := D.map ⟨Subtype.val, Subtype.val_injective⟩
  have hKpos : (0 : ℝ) < Fintype.card K := Nat.cast_pos.mpr Fintype.card_pos
  have hKcard_ne : (Fintype.card K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let f₁ : G → ℂ := fun x => (Fintype.card K : ℂ)⁻¹ * ∑ h : K, f₀ ((h : G) * x)
  let f₂ : G → ℂ := f₀ - f₁
  have hf₁_inv : ∀ (h : K) (x : G), f₁ ((h : G) * x) = f₁ x := fun h x => by
    simp only [f₁]
    congr 1
    exact Fintype.sum_equiv (Equiv.mulRight h) _ _ fun a => by
      simp only [Equiv.coe_mulRight, Subgroup.coe_mul, mul_assoc]
  have hf₁_regRep : ∀ h : K, regRep (h : G) f₁ = f₁ := fun h => by
    funext x
    simpa only [regRep, Subgroup.coe_inv] using hf₁_inv h⁻¹ x
  have hf₁_inner : l2Inner f₁ f₁ = l2Inner f₀ f₁ := by
    rw [l2Inner_eq_sum]
    have hsplit : ∀ x : G, f₁ x * (starRingEnd ℂ) (f₁ x) =
        ∑ h : K, (Fintype.card K : ℂ)⁻¹ * (f₀ ((h : G) * x) * (starRingEnd ℂ) (f₁ x)) := fun x => by
      have hx : f₁ x = (Fintype.card K : ℂ)⁻¹ * ∑ h : K, f₀ ((h : G) * x) := rfl
      conv_lhs => arg 1; rw [hx]
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun h _ => ?_
      ring
    simp_rw [hsplit]
    rw [Finset.sum_comm]
    have hterm : ∀ h : K, ∑ x : G, (Fintype.card K : ℂ)⁻¹ *
        (f₀ ((h : G) * x) * (starRingEnd ℂ) (f₁ x)) =
        (Fintype.card K : ℂ)⁻¹ * l2Inner f₀ f₁ := fun h => by
      rw [← Finset.mul_sum]
      congr 1
      have h1 : ∀ x : G, f₀ ((h : G) * x) * (starRingEnd ℂ) (f₁ x) =
          f₀ ((h : G) * x) * (starRingEnd ℂ) (f₁ ((h : G) * x)) := fun x => by
        rw [hf₁_inv h x]
      simp_rw [h1]
      rw [← l2Inner_eq_sum (fun x => f₀ ((h : G) * x)) (fun x => f₁ ((h : G) * x)),
        l2Inner_mulLeft_eq]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hKcard_ne, one_mul]
  have hf₂_orth : l2Inner f₂ f₁ = 0 := by
    simp only [f₂, l2Inner_sub_left, hf₁_inner, sub_self]
  have hf₁_orth : l2Inner f₁ f₂ = 0 := by
    rw [l2Inner_conj_symm, hf₂_orth, map_zero]
  have hf₀_split : f₀ = f₁ + f₂ := by
    simp only [f₂, add_sub_cancel]
  have hpyth : (l2Inner f₁ f₁).re + (l2Inner f₂ f₂).re = 1 := by
    have hsum : l2Inner f₀ f₀ = l2Inner f₁ f₁ + l2Inner f₂ f₂ := by
      conv_lhs => rw [hf₀_split]
      rw [l2Inner_add_left, l2Inner_add_right, l2Inner_add_right, hf₁_orth, hf₂_orth,
        add_zero, zero_add]
    rw [← Complex.add_re, ← hsum, hf₀, Complex.one_re]
  have hf₂_lb : c ^ 2 / 4 ≤ (l2Inner f₂ f₂).re := by
    have hdiff : f₀ - regRep g f₀ = f₂ - regRep g f₂ := by
      have hg_inv : regRep g f₁ = f₁ := hf₁_regRep ⟨g, hgK⟩
      funext x
      have hx := congrFun hg_inv x
      simp only [Pi.sub_apply, f₂, regRep] at hx ⊢
      rw [hx]
      ring
    have htri : c ≤ 2 * ‖WithLp.toLp 2 f₂‖ := by
      have h1 : WithLp.toLp 2 (f₂ - regRep g f₂) =
          WithLp.toLp 2 f₂ - WithLp.toLp 2 (regRep g f₂) := rfl
      calc c
          ≤ ‖WithLp.toLp 2 (f₀ - regRep g f₀)‖ := hmove
        _ = ‖WithLp.toLp 2 (f₂ - regRep g f₂)‖ := by rw [hdiff]
        _ = ‖WithLp.toLp 2 f₂ - WithLp.toLp 2 (regRep g f₂)‖ := by rw [h1]
        _ ≤ ‖WithLp.toLp 2 f₂‖ + ‖WithLp.toLp 2 (regRep g f₂)‖ := norm_sub_le _ _
        _ = 2 * ‖WithLp.toLp 2 f₂‖ := by rw [norm_toLp_regRep_eq]; ring
    have hsq : c ^ 2 ≤ (2 * ‖WithLp.toLp 2 f₂‖) ^ 2 := by
      nlinarith [norm_nonneg (WithLp.toLp 2 f₂)]
    rw [mul_pow, norm_toLp_sq_eq] at hsq
    linarith
  have hD'card : D'.card = D.card := Finset.card_map _
  have hD'symm : ∀ s ∈ D', s⁻¹ ∈ D' := by
    intro s hs
    simp only [D', Finset.mem_map, Function.Embedding.coeFn_mk] at hs ⊢
    obtain ⟨h, hhD, rfl⟩ := hs
    refine ⟨h⁻¹, ?_, Subgroup.coe_inv K h⟩
    rw [mem_finsetInter] at hhD ⊢
    simpa only [Subgroup.coe_inv] using hSsymm (h : G) hhD
  have hTD'_f₁ : markovOp D' f₁ = f₁ := by
    funext x
    rw [markovOp_apply]
    have hsum : ∑ γ ∈ D', f₁ (γ * x) = (D'.card : ℂ) * f₁ x := by
      have hconst : ∀ γ ∈ D', f₁ (γ * x) = f₁ x := by
        intro γ hγ
        simp only [D', Finset.mem_map, Function.Embedding.coeFn_mk] at hγ
        obtain ⟨h, _, rfl⟩ := hγ
        exact hf₁_inv h x
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    rw [hsum, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (hD'card.symm ▸ hDne)), one_mul]
  have hTD'_orth : l2Inner (markovOp D' f₂) f₁ = 0 := by
    rw [l2Inner_markovOp_selfAdjoint D' hD'symm, hTD'_f₁, hf₂_orth]
  have hTD'_f₀ : (l2Inner (markovOp D' f₀) f₀).re =
      (l2Inner f₁ f₁).re + (l2Inner (markovOp D' f₂) f₂).re := by
    have hceq : l2Inner (markovOp D' f₀) f₀ = l2Inner f₁ f₁ + l2Inner (markovOp D' f₂) f₂ := by
      conv_lhs => rw [hf₀_split]
      rw [map_add, hTD'_f₁, l2Inner_add_left, l2Inner_add_right, l2Inner_add_right,
        hf₁_orth, hTD'_orth, add_zero, zero_add]
    rw [hceq, Complex.add_re]
  have hTD'_f₂ : (l2Inner (markovOp D' f₂) f₂).re ≤ lambda1 K D * (l2Inner f₂ f₂).re := by
    let φ : G → (K → ℂ) := fun x h => f₂ ((h : G) * x)
    have hφ_orth : ∀ x : G, l2Inner (φ x) 1 = 0 := fun x => by
      simp only [l2Inner_eq_sum, φ, Pi.one_apply, map_one, mul_one, f₂, Pi.sub_apply,
        Finset.sum_sub_distrib]
      have hsum_f₁ : ∑ h : K, f₁ ((h : G) * x) = ∑ h : K, f₀ ((h : G) * x) := by
        have hconst : ∀ h : K, f₁ ((h : G) * x) = f₁ x := fun h => hf₁_inv h x
        simp_rw [hconst]
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        simp only [f₁, ← mul_assoc, mul_inv_cancel₀ hKcard_ne, one_mul]
      rw [hsum_f₁, sub_self]
    have hφ_markov : ∀ (x : G) (h : K), markovOp D (φ x) h = markovOp D' f₂ ((h : G) * x) :=
      fun x h => by
        rw [markovOp_apply, markovOp_apply, hD'card]
        congr 1
        simp only [D', Finset.sum_map, Function.Embedding.coeFn_mk, φ, Subgroup.coe_mul, mul_assoc]
    have hpt : ∀ x : G, (l2Inner (markovOp D (φ x)) (φ x)).re ≤
        lambda1 K D * (l2Inner (φ x) (φ x)).re :=
      fun x => re_l2Inner_markovOp_le_lambda1 D (φ x) (hφ_orth x)
    have hsum_le := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hpt x
    have hlhs : ∑ x : G, (l2Inner (markovOp D (φ x)) (φ x)).re =
        (Fintype.card K : ℝ) * (l2Inner (markovOp D' f₂) f₂).re := by
      have hc : ∑ x : G, l2Inner (markovOp D (φ x)) (φ x) =
          (Fintype.card K : ℂ) * l2Inner (markovOp D' f₂) f₂ := by
        conv_lhs =>
          arg 2
          ext x
          rw [l2Inner_eq_sum]
        rw [Finset.sum_comm]
        have hterm : ∀ h : K, ∑ x : G, markovOp D (φ x) h * (starRingEnd ℂ) (φ x h) =
            l2Inner (markovOp D' f₂) f₂ := fun h => by
          simp_rw [hφ_markov]
          rw [← l2Inner_eq_sum (fun x => markovOp D' f₂ ((h : G) * x)) (fun x => f₂ ((h : G) * x)),
            l2Inner_mulLeft_eq]
        simp_rw [hterm]
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← Complex.re_sum, hc, ← Complex.ofReal_natCast, Complex.re_ofReal_mul]
    have hrhs : ∑ x : G, lambda1 K D * (l2Inner (φ x) (φ x)).re =
        (Fintype.card K : ℝ) * (lambda1 K D * (l2Inner f₂ f₂).re) := by
      rw [← Finset.mul_sum]
      have hc : ∑ x : G, l2Inner (φ x) (φ x) = (Fintype.card K : ℂ) * l2Inner f₂ f₂ := by
        conv_lhs =>
          arg 2
          ext x
          rw [l2Inner_eq_sum]
        rw [Finset.sum_comm]
        have hterm : ∀ h : K, ∑ x : G, φ x h * (starRingEnd ℂ) (φ x h) = l2Inner f₂ f₂ := fun h => by
          rw [← l2Inner_eq_sum (fun x => f₂ ((h : G) * x)) (fun x => f₂ ((h : G) * x)),
            l2Inner_mulLeft_eq]
        simp_rw [hterm]
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hre : ∑ x : G, (l2Inner (φ x) (φ x)).re = (Fintype.card K : ℝ) * (l2Inner f₂ f₂).re := by
        rw [← Complex.re_sum, hc, ← Complex.ofReal_natCast, Complex.re_ofReal_mul]
      rw [hre]
      ring
    rw [hlhs, hrhs] at hsum_le
    exact le_of_mul_le_mul_left hsum_le hKpos
  have h1_sub_nonneg : 0 ≤ 1 - lambda1 K D := sub_nonneg.mpr (lambda1_le_one D)
  have hcomb : (1 - lambda1 K D) * (l2Inner f₂ f₂).re ≤ 1 - (l2Inner (markovOp D' f₀) f₀).re := by
    linarith
  exact (mul_le_mul_of_nonneg_left hf₂_lb h1_sub_nonneg).trans hcomb

end LemmaA2Helpers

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
  have _ := hSgen
  let F : Fin k → ℝ := fun i =>
    let D := finsetInter S (H i)
    if D.card = 0 then (0 : ℝ) else
      (D.card : ℝ) / S.card * ((1 - lambda1 (H i) D) / (2 * (k : ℝ) ^ 2))
  have hbdd : BddBelow (Set.range F) := (Set.finite_range F).bddBelow
  have hle_of : ∀ i : Fin k, F i ≤ 1 - lambda1 G S → (⨅ j : Fin k, F j) ≤ 1 - lambda1 G S :=
    fun i hi => (ciInf_le hbdd i).trans hi
  by_cases hsub : Subsingleton G
  · have : Subsingleton (H ⟨0, hk⟩) := ⟨fun a b => Subtype.ext (Subsingleton.elim a.1 b.1)⟩
    refine hle_of ⟨0, hk⟩ ?_
    rw [lambda1_of_subsingleton S, sub_zero]
    dsimp only [F]
    set D := finsetInter S (H ⟨0, hk⟩)
    split_ifs with hD0
    · norm_num
    · rw [lambda1_of_subsingleton D, sub_zero]
      have hDleS : D.card ≤ S.card := by
        have hsub' : D.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ S := by
          intro x hx
          simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hx
          obtain ⟨h, hh, rfl⟩ := hx
          exact (mem_finsetInter S (H ⟨0, hk⟩) h).mp hh
        simpa only [Finset.card_map] using Finset.card_le_card hsub'
      have hSpos : (0 : ℝ) < S.card := Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.pos_of_ne_zero hD0) hDleS)
      have hrat : (D.card : ℝ) / S.card ≤ 1 := (div_le_one hSpos).mpr (Nat.cast_le.mpr hDleS)
      have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
      have hden : (1 : ℝ) ≤ 2 * (k : ℝ) ^ 2 := by nlinarith
      have hfrac : (1 : ℝ) / (2 * (k : ℝ) ^ 2) ≤ 1 := (div_le_one (by positivity)).mpr hden
      have hfrac_nn : 0 ≤ (1 : ℝ) / (2 * (k : ℝ) ^ 2) := by positivity
      nlinarith
  · by_cases hempty : ∃ i : Fin k, (finsetInter S (H i)).card = 0
    · obtain ⟨i₀, hi₀⟩ := hempty
      refine hle_of i₀ ?_
      simp only [F, hi₀, ↓reduceIte]
      linarith [lambda1_le_one S]
    · push Not at hempty
      have : Nontrivial G := not_subsingleton_iff_nontrivial.mp hsub
      have : Fintype G := Fintype.ofFinite G
      obtain ⟨f₀, hf₀1, hf₀0, hf₀eig⟩ := exists_eigenfunction_lambda1 S hSsymm
      obtain ⟨g₀, hg₀⟩ := exists_regRep_re_le_zero hf₀1 hf₀0
      obtain ⟨x, hxH, rfl⟩ := hprod g₀
      obtain ⟨i₀, hi₀⟩ := exists_step_ge_sqrt_two_div hk x f₀ hg₀
      refine hle_of i₀ ?_
      dsimp only [F]
      set K := H i₀
      set D := finsetInter S K
      have hDne : D.card ≠ 0 := hempty i₀
      split_ifs with hD0
      · exact (hDne hD0).elim
      set D' : Finset G := D.map ⟨Subtype.val, Subtype.val_injective⟩
      have hD'sub : D' ⊆ S := by
        intro s hs
        simp only [D', Finset.mem_map, Function.Embedding.coeFn_mk] at hs
        obtain ⟨h, hh, rfl⟩ := hs
        exact (mem_finsetInter S K h).mp hh
      have hD'card : D'.card = D.card := Finset.card_map _
      have hDpos : (0 : ℝ) < D.card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hDne)
      have hDleS : D.card ≤ S.card := hD'card ▸ Finset.card_le_card hD'sub
      have hSpos : (0 : ℝ) < S.card := Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.pos_of_ne_zero hDne) hDleS)
      have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      have hsub_bd := subgroup_avg_bound K S hSsymm hDne f₀ hf₀1 (hxH i₀) (by positivity) hi₀
      have hsq_eq : (Real.sqrt 2 / (k : ℝ)) ^ 2 / 4 = 1 / (2 * (k : ℝ) ^ 2) := by
        rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        field_simp [hkpos.ne']
        ring
      have hA3 : (1 - lambda1 K D) / (2 * (k : ℝ) ^ 2) ≤ 1 - (l2Inner (markovOp D' f₀) f₀).re := by
        have h1 : (1 - lambda1 K D) * (1 / (2 * (k : ℝ) ^ 2)) =
            (1 - lambda1 K D) / (2 * (k : ℝ) ^ 2) := by ring
        rw [← h1, ← hsq_eq]
        exact hsub_bd
      have hlam_eq : (l2Inner (markovOp S f₀) f₀).re = lambda1 G S := by
        rw [hf₀eig, l2Inner_smul_left, hf₀1, mul_one, Complex.ofReal_re]
      have hA4 : (D.card : ℝ) / (S.card : ℝ) * (1 - (l2Inner (markovOp D' f₀) f₀).re) ≤
          1 - lambda1 G S := by
        rw [← hlam_eq, re_l2Inner_markovOp_self S f₀, re_l2Inner_markovOp_self D' f₀]
        have hrewS : 1 - (S.card : ℝ)⁻¹ * ∑ γ ∈ S, (l2Inner (fun y => f₀ (γ * y)) f₀).re =
            (S.card : ℝ)⁻¹ * ∑ γ ∈ S, (1 - (l2Inner (fun y => f₀ (γ * y)) f₀).re) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, mul_sub,
            inv_mul_cancel₀ hSpos.ne']
        have hrewD : (D.card : ℝ) * (1 - (D'.card : ℝ)⁻¹ *
            ∑ γ ∈ D', (l2Inner (fun y => f₀ (γ * y)) f₀).re) =
            ∑ γ ∈ D', (1 - (l2Inner (fun y => f₀ (γ * y)) f₀).re) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hD'card, mul_sub,
            mul_one, ← mul_assoc, mul_inv_cancel₀ hDpos.ne', one_mul]
        have hsum_le : ∑ γ ∈ D', (1 - (l2Inner (fun y => f₀ (γ * y)) f₀).re) ≤
            ∑ γ ∈ S, (1 - (l2Inner (fun y => f₀ (γ * y)) f₀).re) :=
          Finset.sum_le_sum_of_subset_of_nonneg hD'sub fun γ _ _ => by
            have h := re_l2Inner_mulLeft_le γ f₀
            rw [hf₀1, Complex.one_re] at h
            linarith
        rw [hrewS, div_eq_inv_mul, mul_assoc, hrewD]
        exact mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hSpos.le)
      exact (mul_le_mul_of_nonneg_left hA3 (div_nonneg hDpos.le hSpos.le)).trans hA4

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
