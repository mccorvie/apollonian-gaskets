# External Licensed Lean 4 Prerequisite Survey (`Apollonian/External/SURVEY.md`)

Verified catalog of permissively licensed (**Apache-2.0**) Lean 4 modules matching prerequisites of Bourgain & Kontorovich (with Appendix by Varjú), *On the local-global conjecture for integral Apollonian gaskets*.

All entries below were opened directly from pinned public commits and checked for `sorry`-freeness, absence of `@[megatheorem]` / `axiom`, Lean toolchain version, and license.

## Upstream Repositories Surveyed

| Repository | Pinned Commit / Tag | Lean Version | License | Notes |
|---|---|---|---|---|
| `google-deepmind/formal-papers` (`PaperLib`) | `6fbdced1be` (`main`) | `v4.36.0` (**exact match**) | Apache-2.0 | Depends on `mathlib@v4.36.0`, `TauCeti@v4.36.0`, `cslib@v4.36.0`, `cslib-frontier@release-v4.36.0` |
| `TauCetiProject/TauCeti` | `v4.36.0` tag (`3615c5f481` on `main` is `v4.37.0-rc2`) | `v4.36.0` tag (**exact match**) | Apache-2.0 | Pure Lean, zero `sorry` enforced in CI |
| `leanprover-community/physlib` | `70378f5d73` (`master`) | `v4.36.0` (**exact match**) | Apache-2.0 | `SL(2, ℂ) → SO⁺(3, 1)` double cover & Lorentz group |
| `AlexKontorovich/PrimeNumberTheoremAnd` | `main` | — | Apache-2.0 | Analytic number theory / Selberg sieve / Sobolev utilities |
| `leanprover/cslib` | `v4.36.0` (`131fe0f921` on `main`) | `v4.36.0` tag | Apache-2.0 | Minimal overlap with our analytic NT needs |

---

## Verified Clean (`sorry`-Free, `megatheorem`-Free) Candidate Modules

| Prerequisite Needed | Verified Module & Repo | Key Verified Declarations | Status & Dependencies |
|---|---|---|---|
| **Composite & Prime-Power Kloosterman Bounds** (§5.2 Lemmas 5.7, 5.9 — stronger than $3/4$ bound!) | `PaperLib/NumberTheory/Kloosterman/CompositeBound.lean` (`formal-papers@6fbdced1be`, `v4.36.0`) | `norm_kloostermanSum_le_card_divisors`, `norm_kloostermanSum_le_dyadic_two_pow_primeFactors`, `norm_kloostermanSum_le_two_pow_primeFactors_of_odd` | **CLEAN** (292L, imports `PrimePowerBound`, `WeilBound/SharpBound`, `Defs`) |
| **Weil Prime Kloosterman Bound** (§5.2) | `PaperLib/NumberTheory/Kloosterman/WeilBound/SharpBound.lean` (`formal-papers@6fbdced1be`, `v4.36.0`) | `norm_kloostermanSum_prime_le_two_mul_sqrt_gcd`, `norm_kloostermanSum_le_two_mul_sqrt_card` | **CLEAN** (217L) |
| **Twisted / Salié Kloosterman Bound** (§5.2 Lemmas 5.7, 5.9) | `PaperLib/NumberTheory/Kloosterman/WeilBound/TwistedBound.lean` (`formal-papers@6fbdced1be`, `v4.36.0`) | `norm_mulCharKloostermanSum_le_two_mul_sqrt_card` | **CLEAN** (986L) |
| **Quadratic Gauss Sums (incl. exact 2-adic $\sqrt{2}$ factor)** (§5.2 Lemma 5.5) | `PaperLib/NumberTheory/GaussSum/GeneralQuadratic.lean` & `LinearQuadratic.lean` & `LandsbergSchaar.lean` (`formal-papers@6fbdced1be`, `v4.36.0`) | `norm_sq_linQuadGaussSum_le`, `norm_linQuadGaussSum_le_sqrt_two_mul`, `norm_quadPhaseCoeff_le_sqrt_two_div`, `quadGaussSum_mul_sq` | **CLEAN** (760L / 583L) |
| **Divisor Bound $\tau(n) \le C(\varepsilon) n^\varepsilon$** (§5.2, §6, §8, §9) | `PaperLib/NumberTheory/Divisor/WigertBound.lean` (`formal-papers@6fbdced1be`, `v4.36.0`) | `card_divisors_le_divisorRpowBoundConst_mul_rpow`, `divisorRpowBoundConst_pos` | **CLEAN** (353L, **0 external imports — pure Mathlib!**) |
| **Multivariate (2D) Poisson Summation** (§7 Lemma 7.1) | `PaperLib/Analysis/Fourier/MultivariatePoissonSummation.lean` (`formal-papers@6fbdced1be`, `v4.36.0`) | Multivariate lattice Poisson summation on `Fin n → ℝ` | **CLEAN** (875L) |
| **Multivariate Non-Stationary Phase** (§7 Prop. 7.2, §8 Lemma 8.1) | `PaperLib/Analysis/Microlocal/NonstationaryPhase.lean` (`formal-papers@6fbdced1be`, `v4.36.0`) & `TauCeti/Analysis/Fourier/NonstationaryPhase/Quadratic.lean` | `exists_one_add_abs_pow_mul_norm_wkbFourierTransform_le`; `exists_norm_integral_cexp_mul_le_of_mul_abs_le` | **CLEAN** (853L; TauCeti quadratic file has **0 external imports!**) |
| **Quadratic Stationary Phase & Van der Corput** (§7 Prop. 7.2, §8 Lemma 8.1) | `PaperLib/Analysis/Microlocal/QuadraticStationaryPhase.lean` (`formal-papers@6fbdced1be`, `v4.36.0`) & `TauCeti/Analysis/Fourier/{StationaryPhase/QuadraticIntegral,VanDerCorput}.lean` | `exists_norm_integral_sum_sq_sub_le`, `norm_integral_mul_cexp_le_of_le_abs_iteratedDerivWithin` | **CLEAN** (768L / 173L / 341L) |
| **Binary Quadratic Forms, `SL₂(ℤ)` Class Finiteness & Gauss Reduction** (§5.2 Lemmas 5.10–5.14) | `TauCeti/NumberTheory/BinaryQuadraticForm/{Basic,FiniteClasses,ClassNumberSum,Content,CoprimeValue}.lean` & `PaperLib/NumberTheory/BinaryQuadraticForm/Cornacchia/GaussReduction.lean` | `BinaryQuadraticForm`, `exists_finset_forall_exists_smul_mem`, `finite_orbitRel_quotient_of_forall_discrim_eq`, `gaussShiftExp` | **CLEAN** (669L / 99L / 558L) |
| **Ramanujan Sums & Singular Series** (§6 Theorem 6.1) | `PaperLib/NumberTheory/ArithmeticFunction/RamanujanSum.lean` & `TauCeti/NumberTheory/CircleMethod/{RamanujanSum,SingularSeries}.lean` | `ramanujanSum`, `ramanujanSum_def`, `singularSeriesTerm` | **CLEAN** (907L / 356L / 381L) |
| **Matrix / Graph Spectral Gap** (Appendix Lemma A.2, Thm. A.1) | `PaperLib/Analysis/Spectral/MatrixSpectralGap.lean` & `TauCeti/Combinatorics/WeightedGraph/SpectralGap.lean` | `eigenvaluesInc_mono`, `eigenvaluesInc_eq_eigenvalues₀_rev`, weighted graph spectral gap | **CLEAN** (777L / 548L) |
| **$\mathrm{SL}_2(\mathbb{C}) \to \mathrm{SO}^+(3,1)$ Spin Cover** (§2.3, §4) | `Physlib/Relativity/SL2C/Cover.lean` (`physlib@70378f5d73`, `v4.36.0`) | `toRestrictedLorentzGroup_surjective`, `exists_unitary_toLorentzGroup_eq` | **CLEAN** (160L) |
| **Hyperbolic Geometry / Kleinian Groups / Patterson–Sullivan** (§4, optional) | `PaperLib/Geometry/Hyperbolic/PattersonSullivan/PoincareBall.lean` & `TauCeti/Geometry/Manifold/Riemannian/Hyperbolic/Kleinian/{Basic,Covolume,DirichletDomain}.lean` | `poincareBallEmbed`, `IsTorsionFreeKleinian` | **CLEAN** (1008L / 148L) |

## Recommended Integration Options
1. **Option E1 (Lake `[[require]]` `TauCeti@v4.36.0` + `FormalPapers@6fbdced1be`):** Instant access to all verified `v4.36.0` modules (`PaperLib.*` and `TauCeti.*`); Lake builds *only* the leaf modules imported by `Apollonian` (never all 96k modules), shared across all worktrees via `.lake/packages` symlink.
2. **Option E2 (Surgical Vendoring into `Apollonian/External/`):** Copy only the exact needed leaf files (starting with pure-Mathlib `WigertBound.lean`, `NonstationaryPhase/Quadratic.lean`, plus minimal Kloosterman/Gauss/Poisson/BinaryQuadForm closures) with unmodified Apache-2.0 license and `attribution/entries/*.json`.
