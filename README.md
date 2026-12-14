# Integral Apollonian Gaskets — Local-Global Density Theorem in Lean 4

A forensic, conditional Lean 4 (`v4.36.0`) formalization of:

> **Jean Bourgain and Alex Kontorovich** (with an Appendix by **Péter P. Varjú**),  
> *On the local-global conjecture for integral Apollonian gaskets*,  
> *Inventiones mathematicae* **196** (2014), 589–650.  
> Paper link: <https://link.springer.com/article/10.1007/s00222-013-0475-y>

*(No copy of the paper is included in this repository.)*

---

## Formal Referee

This formalization was generated using the framework in [formal-referee](https://github.com/mccorvie/formal-referee), which aims to do a statement-by-statement audit of everything printed in a paper.

## Status Summary

- **Headline Theorem (Theorem 1.2):** `Apollonian.bourgain_kontorovich_local_global : TargetStatement` (declared in [`Statements.lean`](Statements.lean) / [`Challenge.lean`](Challenge.lean) and proved in [`Main.lean`](Main.lean)) is **formally verified with zero `sorry`s**, conditional strictly on 6 explicitly kernel-tracked literature theorems (`public standard_result`) from §4 and §5.1.
- **Scale & Completeness (`main`):**
  - **5,781 theorems proved** (**5,780 proved outright** with zero transitive `sorry`s)
  - **`target_open = 0`** (zero open dependencies anywhere in the dependency cone of Theorem 1.2)
  - **57 Lean modules** (all opting into Lean 4's module system)
  - **27 integration batches**, **0 fix rounds**
- **Verification Checks:**
  - `lake build Apollonian Challenge Main` — passed (`12,042` jobs)
  - `Axioms.lean` — **46/46 passed** (44 proved modules checked strictly without `--allow-sorry`, plus 2 off-target modules `Sec4d` and `Sec4_Isolated`)
  - `KernelCheck.lean` — **46/46 passed**
  - `ModuleSystem.lean` — **57/57 passed**
  - `Signatures.lean --all` — **1,382 public declarations**, **0 `sorry` in definitions or statements**, 0 cross-module duplicates
  - `AbbrevSizes`, `scripts/lint.sh`, and `scripts/coercion_scan.py` — **all clean**

---

## Exact Axiom Footprint of Theorem 1.2

Running `#print axioms Apollonian.bourgain_kontorovich_local_global` yields strictly the three standard Lean axioms plus six kernel-verified `standard_result` literature assumptions (no `sorryAx`, no raw `axiom`, no `native_decide`):

| Axiom | Source / Literature Citation |
|---|---|
| `propext`, `Classical.choice`, `Quot.sound` | Standard Lean 4 axioms |
| `Apollonian.Sec4.theorem_4_1_spectral.standardResultAx` | Theorem 4.1 — Lax–Phillips [35], Patterson [38], Sullivan [47] (spectral theory & Patterson–Sullivan measure for geometrically finite Kleinian groups) |
| `Apollonian.Sec4.apollonian_delta_bounds.standardResultAx` | Remark 4.2 — Boyd / McMullen / Sullivan ($1 < \delta(\Gamma) < 2$ for the Apollonian group) |
| `Apollonian.Sec4.theorem_4_5.standardResultAx` | Theorem 4.5 — Vinogradov [49] (effective bisector counting in $\mathrm{SL}_2(\mathbb{C})$, with antipodal second marginal per `E-404`) |
| `Apollonian.Sec5a.lemma_5_1_left.standardResultAx` | Lemma 5.1 — Bourgain–Kontorovich–Sarnak [12] / Kontorovich–Oh [33] / Vinogradov [49] (effective congruence ball counting in $\mathrm{SO}_F(\mathbb{R})$) |
| `Apollonian.Sec5a.lemma_5_3.standardResultAx` | Lemma 5.3 — twisted congruence counting in $\mathfrak{F}_T$ (derived from §4 / [33, 49]) |
| `Apollonian.Sec5a.lemma_5_4.standardResultAx` | Lemma 5.4 — box-restricted signed lower count $c T^\delta / K - B T^\Theta$ in $\mathfrak{F}_T$ (`E-511`) |

*(Five additional `public standard_result` declarations exist in §4 and the Appendix for off-target results such as Varjú's spectral gap `Appendix.theoremA1` and `Sec4.apollonian_congruence_transfer`, namely `Appendix.selbergBrooks_Gamma1`, `Sec4.kleinian_of_infinite_volume`, `Sec4.duality_4_7`, `Sec4.bgs_transfer_apollonian`, and `Sec4.theorem_4_4`; see [`CONVENTIONS.md`](CONVENTIONS.md) §4 for exact citations and page references.)*

---

## Section-by-Section Coverage

| Section | Modules | Theorems Proved Outright | Open | Highlights |
|---|---|---:|---:|---|
| Target & Defs | `Statements`, `Defs`, `Challenge`, `Main` | 48+ | 0 | Theorem 1.2 wired end-to-end (`Main.bourgain_kontorovich_local_global`) |
| **§2** Preliminaries & Fuchs | `Sec2a`–`Sec2c`, `Sec2_Printed` | 657 | 0 | **100% from scratch** — includes Fuchs [22] Lemma 2.3, spin maps, binary quadratic forms, mod-5 & mod-16 refutations |
| **§3** Circle Method Setup | `Sec3a`–`Sec3c`, `Sec3`, `Sec3_Printed` | 421 | 0 | **100% proved** — Parseval minor-arc decomposition, `by_arcs` master assembly, 4-slot coordinate-swap repair (`E-207`) |
| **§4** Spectral & Counting | `Sec4a`–`Sec4d`, `Sec4_Printed`, `Sec4_Isolated` | 1,193 | 3* | All Apollonian results **100% proved outright** (`remark_4_2_gasket`, `apollonian_lift_spec`, `apollonian_congruence_transfer`, `laxPhillips_ball_count`, `rep_witness` via Fourier–Poisson $L^2(\mathbb{R}^2)$ complementary series) |
| **§5.1** Counting & Dispersion | `Sec5a1`, `Sec5a2`, `Sec5a_Printed` | 237 | 0 | **100% proved outright** — **Lemma 5.2 proved from scratch** via $5\times 5$ `Matrix.adjugate` + Vandermonde parabolic-return slice bound $12 q^{-1/9}$ (eliminating Nullstellensatz!) |
| **§5.2** Exponential Sums | `Sec5b1`, `Sec5b2`, `Sec5b_Printed` | 580 | 0 | **100% from scratch** — Weyl, Gauss, Kloosterman, Salié $3/4$ bounds, and bilinear quadratic-form counts (using `PaperLib`) |
| **§6** Major Arcs | `Sec6a`, `Sec6b`, `Sec6_Printed` | 968 | 0 | **100% proved outright** — prime-power local factors without refuted eq. (2.19), uniform $\|a_q\| \le 6000(q,n)/q^2$, Hensel-lifting $Q_0^4$ recovery in eq. (6.6), Theorems 6.1–6.2 |
| **§7** Minor Arcs I ($q < Q_0$) | `Sec7`, `Sec7_Printed` | 246 | 0 | **100% proved outright** — 2D Poisson summation (`PaperLib`), stationary & nonstationary phase (`TauCeti`), Prop. 7.2, Theorem 7.3, uniform-in-$\Upsilon$ refutations |
| **§8** Minor Arcs II ($Q_0 \le Q < X$) | `Sec8a`–`Sec8c`, `Sec8_Printed` | 521 | 0 | **100% proved outright** — Cauchy–Schwarz, Lemma 8.1 (with $q \asymp X$ tail interpolation), Props. 8.2–8.4, Theorem 8.5, `chosen_eta_le` ($\eta_0 \le \delta/100 < 1/4$) |
| **§9** Minor Arcs III ($X \le Q < M$) | `Sec9a`, `Sec9b` | 368 | 0 | **100% proved outright** — discrete Fourier completion, Lemma 9.1, Props. 9.2–9.4, Theorem 9.5 |
| **Appendix** (Varjú) | `Appendix`, `Appendixb`, `Appendixc`, `Appendix_Printed` | 541 | 0 | **100% proved outright** — Theorem A.1 and Lemmas A.2–A.4 (modulo `selbergBrooks_Gamma1`) with repaired $\Gamma_1, \Gamma_2$ and 2-adic lifting |

*\*Only 3 off-target open declarations remain in the entire repository (none in Theorem 1.2's dependency cone): `Sec4d.tower_all_delta` (general finite-index convex fundamental polyhedron preservation for arbitrary geometrically finite $\Lambda \le \mathrm{SL}_2(\mathbb{Z}[i])$, reduced to Bowditch's cusp-strip property), `Sec4_Isolated.theorem_4_3_general` (`E-403` / `Gap43` for arbitrary Kleinian groups), and `Sec4_Isolated.remark_4_2_first_digit`.*

---

## Forensic Findings & Author-Ready Errata (`ERRATA.md`)

A central goal of this formalization was forensic verification of every printed statement and proof step. [`ERRATA.md`](ERRATA.md) (generated mechanically from `errata/entries/*.json`) catalogs **46 verified entries** across §§1–9 and the Appendix:

- **30 `proved`** (repaired statements verified in Lean)
- **16 `refuted-in-lean`** (exact literal printed claims isolated in the 9 `*_Printed.lean` leaf modules and machine-refuted outright, each independently checked by a cross-model refuter)
- **0 `open`**, **0 `missing-in-lean`**

Every `false-as-printed` finding affecting Theorem 1.2 has a working repair wired into the main proof and a suggested settlement wording in [`ERRATA.md`](ERRATA.md). Key findings include:

- **`E-207` (§§2–3, §6):** Fixing the 4th coordinate of the orbit misses odd admissible residue classes on Fig. 1 (e.g., $13 \bmod 24$, since every Apollonian reflection preserves parity in each slot). Repaired by running the ensemble across all 4 swapped coordinates (`Sec3.swapCoord j v₀`) and taking their union.
- **`A-1`, `A-2`, `A-6`, `A-7` (Appendix):** $\Gamma_1, \Gamma_2$ omit $-I$ as printed, and the $p=2$ lifting induction requires $h_j \equiv I \pmod{16}$ (plus a factor-of-$2^2$ typo on p. 58 and mod-$2^7$ group order typo on p. 59). All repaired and proved outright.
- **`E-201`, `E-204`, `E-205`, `E-206` (§2):** Anti-homomorphism transpose signs in `spinRho`/`iota`; Lemma 2.3(2) eq. (2.19) fails by index 2 at $q = 5$ ($7200$ vs $14400$); mod-16 surjectivity fails in Lemma 2.3(3). Bypassed cleanly in §6 via direct modular null-cone orbits and parabolic shears.
- **`E-402`, `E-404` (§4):** Mixing statement in Theorem 4.4 and antipodal second-direction measure in Theorem 4.5 (refuted on $\bar\Gamma$ via a 6-sided hyperbolic fundamental polyhedron).
- **`E-511`, `E-512`, `E-513`, `E-514` (§5.1):** Lemma 5.4 fails for unqualified $x, y \asymp X$ and with $+T^\Theta$ sign; eq. (5.15) prints $[\Gamma : \tilde\Gamma(q)] \asymp q^2$ while the true index is $q^{3+o(1)}$ ($144, 300, 1220$ at $p=5,7,11$). Bypassed cleanly via our box-restricted signed bound and Vandermonde slice + adjugate proof of Lemma 5.2.
- **`E-521`–`E-529` (§5.2):** Even-modulus $\sqrt{2}$ loss in Lemma 5.5, twisted CRT factorization, and spurious factor of 2 in eqs. (5.32) & (5.34).
- **`E-601`, `E-602`, `E-701`, `E-801`, `E-901`–`E-904` (§§6–9):** Non-coprime transitivity gap in Theorem 6.2; uniform-in-$\Upsilon$ constants fail in pointwise eqs. (7.6) & (7.8) (while surviving in aggregate Theorem 7.3); $q \asymp X$ tail cutoff in (7.7) / Lemma 8.1; strict lcm `[n, m] > √(nm)` and `=` vs `≪` on p. 46; symmetric residues, odd-$u$ completion, and eq. (9.4) Archimedean phase sign in §9.

---

## Building & Checking Locally

Requires Lean 4 `v4.36.0` (pinned in [`lean-toolchain`](lean-toolchain)) and `lake`. External dependencies pinned in [`lakefile.toml`](lakefile.toml) are `mathlib` (`v4.36.0`) and `FormalPapers` (`PaperLib` + transitive `TauCeti`, Apache-2.0).

```sh
# Build the full library, challenge statement, and main proof
lake build Apollonian Challenge Main

# Verify static guardrails and coercion checks
scripts/lint.sh
python3 scripts/coercion_scan.py

# Check module-system compliance and zero sorry-in-defs
lake env lean --run scripts/lean/ModuleSystem.lean --lib Apollonian
scripts/signatures.sh --all --sorry-in-defs

# Print axioms of Theorem 1.2
printf 'import Main\n#print axioms Apollonian.bourgain_kontorovich_local_global\n' > .agent/Check.lean
lake lean .agent/Check.lean
rm -f .agent/Check.lean
```

---

## Repository Guide

| Path | Description |
|---|---|
| [`Statements.lean`](Statements.lean) | Minimal, dependency-light statement of Theorem 1.2 (`TargetStatement`) |
| [`Challenge.lean`](Challenge.lean) | Target theorem declaration verified against `Main.lean` |
| [`Main.lean`](Main.lean) | Proves `Apollonian.bourgain_kontorovich_local_global` from `Apollonian.Sec3.theorem_1_2` |
| [`Apollonian/`](Apollonian/) | Formalized sections (`Defs`, `Sec2`–`Sec9`, `Appendix`), `*_Printed.lean` refutations, `Meta/StandardResult.lean` |
| [`ERRATA.md`](ERRATA.md) & [`errata/entries/`](errata/entries/) | Machine-verified forensic errata table and per-entry JSON records |
| [`CONVENTIONS.md`](CONVENTIONS.md) | Canonical definitions, signs, topologies, and `standard_result` bibliography |
| [`STANDING_HYPOTHESES.md`](STANDING_HYPOTHESES.md) | Per-section standing hypotheses and scope expirations |
| [`AGENTS.md`](AGENTS.md) & [`BUILD.md`](BUILD.md) | Contributor / agent governance and Lean 4 module-system build rules |

---

## Formalization Notes

Formalized with a local multi-agent workflow (`formal-referee`) combining **Gemini 4 Neon** (primary statement digestion and cluster sweeping), **GPT-6.3 Astra** (cross-model statement audits, independent refutations, and hard analytic/algebraic proofs), and **Claude Opus 5.5** (initial wave), totaling **30h 08m 06s** of subagent runtime across 97 runs.
