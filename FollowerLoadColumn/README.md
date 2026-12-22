# FollowerLoadColumn Module Guide

- `Defs.lean`: Core definitions (`Delta1`, `kappaRoot`, `kappa0`, `alphaStar`, `IsAdmissible`, `IsInterior`, `deltaMat`, `influenceMat`, `elemSymm`, `IsStableMatrix`, `IsReducedConfig`, `IsActiveStable`, `kappaCritStrict`, `kappaCritActive`, `kappaStarInterior`, `kappaStarStrict`, `kappaStarActive`, `pFun`, `qFun`, `prevNode`, `lastNode`, `gapVec`, `prefixSum`, `tridiagT`, `lowerBanded`, `upperBanded`, `InVariationalSpace`, `quadForm`).
- `Spec.lean` (not shipped in this standalone package): the statement-first specification module against which the archived `receipt.json` was produced. The top-level `Challenge.lean` restates its 28 definitions and 8 compared theorem statements (identical after removing comments and layout), and `comparator.json` configures Palomar's Comparator to compare `Solution.lean` against `Challenge.lean`.
- `Sanity.lean`: Affirmative/negative calibration tests covering all 28 surface definitions plus canonical non-vacuity and outer-binder witnesses for quantified main theorems.
- `Roots.lean`: Existence, uniqueness, sign structure, and strict monotonicity of roots `κ_m` of `Δ₁(x) = sin x - x cos x`, plus properties of `pFun`, `qFun`, and `auxB`.
- `Spectral.lean`: Characteristic polynomial rescaling, Cauchy–Binet formula for `elemSymm (A * diag μ) k`, distinct positive real root stability criterion, and critical-load helpers.
- `G0.lean`: Rescaled influence matrix `κ⁻³ Δ(κ α)` continuous extension to the static Green matrix `G₀` at `κ = 0`, positive-definiteness of `G₀`, and small-`t` determinant positivity.
- `BoundaryReduction.lean`: Proof of Proposition P0 (`degenerate_boundary_reduction`) reducing degenerate boundary configurations while preserving merged tip-mass scale and nonzero Jordan block dimensions.
- `Part1Banded.lean`: Proof of Theorem T1a (`part1_banded_factorization_and_minors`) establishing `L(h) Δ(x) U(h) = T_n(h)` and leading principal minor factorization.
- `Part1Variational.lean`: Proof of Theorem T1b (`part1_variational_equivalence`) via the terminal-shear quadratic form, weak compactness on the left-zero trace space (`w ∈ H¹(0, L)`, `w(0) = 0`), and Euler–Lagrange optimality.
- `Part2.lean`: Box positivity `det Δ(prefixSum h) > 0`, `n = 1` exact critical load `κ₀`, fixed-site hierarchical sequence for all `n ≥ 2`, arithmetic-progression determinant `(2.4)`, and non-attainment at `α*`.
- `IntervalCert.lean`: Pure-kernel fixed-point integer interval arithmetic (`SCALE = 10^10`) verified by `decide +kernel` (zero `native_decide`, zero extra axioms) certifying `π`, `κ₀`, `κ₁`, `κ₂`, `3π/2 - κ₀ < 0.219`, and all finite `n = 3` inequalities.
- `Part3.lean`: Proofs of Theorems T2a, T2b, and T3 (`part2_det_pos_and_lower_bound`, `part2_non_attainment_at_alphaStar`, `part3_universal_upper_bound_and_sandwich`).
- `Part4.lean`: Proof of Theorem T4 (`part4_first_mass_horizon`) via harmonic extension on `[0, x₁]`, Robin–Neumann roots, piecewise `Q`-orthogonality, and strictness off `α*`.
- `Part5.lean`: Proof of Theorem T5 (`part5_first_mass_horizon_and_exact_supremum_le_three`) covering `n = 1, 2, 3`, Subcases 3.1–3.3, and exact global suprema.
- `Verify.lean`: `#print axioms` verification for the 154 explicitly listed public theorems in `FollowerLoadColumn` (8 compared theorems plus 146 supporting public lemmas).
