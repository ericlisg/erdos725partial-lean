# The Godsil–McKay Asymptotic for Latin Rectangles in the Sublinear Range of Erdős Problem 725

## Result achieved

This repository contains a Lean formalization of a partial solution to Erdős
Problem 725.  It specifically settles the problem's entire
sublinear range `k = o(n)`, but not the remaining positive-density or
near-square regimes.  The formalized paper, *The Godsil–McKay Asymptotic for
Latin Rectangles in the Sublinear Range of Erdős Problem 725* (2 August 2026),
proves the following result.  Writing `L(k,n)` for the number of ordered,
labelled `k × n` Latin rectangles, for every prescribed function
`K(n) = o(n)`, uniformly for all `0 ≤ k ≤ K(n)`,

```text
L(k,n)
= (n!)^k ((n)_k / n^k)^n (1 - k/n)^(-n/2) exp(-k/2)
  (1 + O(k/n)).
```

The proof also gives a sharper result for the refined normalization

```text
A_tilde(k,n)
= (n!)^k ((n)_k / n^k)^n
  exp((n (H_n - H_(n-k)) - k) / 2):

log(L(k,n) / A_tilde(k,n)) = O(k^2 / n^2),
L(k,n) / A_tilde(k,n)       = 1 + O(k^2 / n^2).
```

The constants are absolute; only the sufficiently-large-`n` threshold may
depend on the chosen sublinear envelope `K`.

## Why this is significant

The result advances the known range in Erdős Problem 725 as follows:

| Result | Range covered by the Godsil--McKay asymptotic |
|---|---|
| Godsil--McKay | `k = o(n^(6/7))` |
| Public Wormald slides, attributing unpublished work to Leckey--Liebenau--Wormald | `k = o(n / log^3 n)` |
| This paper and formalization | every `k = o(n)` |

Thus the theorem removes the previous power and polylogarithmic restrictions.
It applies even to `k = n / ω(n)` for an arbitrarily slowly growing function
`ω(n) → ∞`, and it does so uniformly across every
prescribed sublinear range rather than only pointwise along one sequence.
This reaches the whole sublinear-height regime and gives quantitative error
bounds, not merely an unquantified asymptotic equivalence.

The formalization is complete for that result.  All 82 project modules
compile under the pinned Lean and mathlib versions; all 69 principal exported
endpoints in `TrustAudit.lean` have been kernel-audited; and no project source
uses `sorry`, `admit`, `native_decide`, or a project-defined axiom.

## Scope relative to Erdős Problem 725

This is a complete formalization of the paper, but a partial solution of the
broader Erdős problem because of its parameter range.  It proves the displayed
asymptotic uniformly for `0 ≤ k ≤ K(n)` whenever `K(n) / n → 0`.  It does not
cover positive-density heights such as `k ∼ αn`, the near-square regime,
or one formula uniformly valid for every `0 ≤ k ≤ n`.

The boundary comes from a concrete analytic condition.  At intermediate
height `m`, the residual deviation matrix has maximum row and column
`ℓ¹`-norm `s(E) = 2m`, while the matching-cluster permanent approximation
used here needs `s(E) = o(n)` for a vanishing uniform error.  Consequently,
the method applies when `m = o(n)` but does not directly settle `m = Θ(n)`.
Positive-density and near-square regimes require a different expansion or an
additional probabilistic reduction.

The low-height appendix is a separate consistency check, not a missing part
of the main proof.  Its height-three derangement/permanent identity is proved
for every `n`; only the numerical table is certified at the six listed values
`n = 3, ..., 8`.  Those finite calculations are not used in the sublinear
asymptotic.  Similarly, declarations named `conditional_*` expose reusable
intermediate interfaces whose hypotheses are later discharged in
`MainTheorem`; they are not assumptions in the exported result.

## Formalization status

The paper's final statements are unconditional relative to their stated
mathematical hypotheses: every intermediate interface introduced by the
formalization is discharged internally, with no project-defined axioms.  The
development uses Lean/mathlib's standard classical foundations.  The verified
library contains the Latin-rectangle and residual-matrix setup, the finite
Penrose/tree-graph inequality, matching and connected cluster expansions, the complete
zero-excess alternating-cycle count and trace identification, truncation and
Gamma-tail estimates, the small-line permanent theorem, the fixed-anchor
switching and regression identities, the one-row extension theorem, the exact
enumeration telescope, the sharp paper partition-weight and positive-excess
bounds, the fixed-height appendix identities, and the refined and coarse
sublinear conclusions.

The principal exported endpoints are:

- `exists_threshold_small_line_log_permanent`, the paper's small-line
  permanent theorem with a constant depending only on the entry bound;
- `pointwise_residual_permanent`, its uniform residual specialization;
- `normalized_partitionPairMobiusWeight_le_sharp`, the exact normalized
  `(4r^3)^g/(2g)!` partition-pair estimate;
- `connectedPartitionAbsoluteContribution_le_paperFixedRG`,
  `paperExcessOneContribution_le`, and
  `paperHigherExcessContribution_isLittleO`, the literal positive-excess
  bounds and uniform little-o conclusion;
- `eventually_valid_adaptiveTruncationParameters`,
  `eventually_paperExcessOneContribution_adaptive_le`,
  `paperHigherExcessContribution_adaptive_isLittleO`,
  `eventually_absoluteMatchingClusterTail_adaptive_le`, and
  `eventually_permanentCycleTail_adaptive_le`, the complete paper estimates
  at its literal adaptive cutoff;
- `one_row_extension_rigidity` and `one_row_extension_ratio_formula`, the
  paper-facing `L¹` and ratio forms of the one-row theorem;
- `uniform_refined_log_bound` and `uniform_coarse_log_rate`, the two
  quantitative logarithmic enumeration estimates;
- `uniform_refined_relative_rate` and `uniform_coarse_relative_rate`, the
  explicit relative-error forms;
- `coarse_pointwise_asymptotic_of_sublinear` and `main_theorem`, the final
  Godsil--McKay asymptotic and bundled headline result;
- `rectangleCount_three_three` through `rectangleCount_three_eight`, the six
  exact `L(3,n)` values in the paper's height-three appendix table.

No Lean source uses `sorry`, `admit`, `native_decide`, or a project-defined
axiom.

## Versions

- Lean: `v4.27.0`
- mathlib: `v4.27.0`

Both versions are pinned by `lean-toolchain` and `lakefile.toml`;
`lake-manifest.json` locks mathlib and its inherited dependencies to exact
commits.

## Build and audit

With [elan](https://github.com/leanprover/elan) installed:

```sh
lake build --wfail
```

The project sets `autoImplicit = false` and `relaxedAutoImplicit = false` in
`lakefile.toml`.  To compile a module directly under the same strict policy:

```sh
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false \
  -DwarningAsError=true \
  LatinRectangles/SublinearFixedT.lean
```

A source-level trust-boundary audit is:

```sh
rg -n '^[[:space:]]*((axiom|constant|opaque)[[:space:]]+[^[:space:]]+[[:space:]]*[:({]|unsafe[[:space:]]+(def|theorem|instance|opaque)|partial[[:space:]]+def|extern[[:space:]]+(def|opaque))\b|\b(sorry|admit|native_decide|implemented_by)\b|debug\.skipKernelTC' \
  LatinRectangles.lean LatinRectangles
```

To report the kernel axioms used by the principal exported endpoints:

```sh
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false \
  -DwarningAsError=true TrustAudit.lean
```

The GitHub Actions workflow performs the same build, rejects proof
placeholders and custom trust escapes, compiles the trust audit under this
strict policy, and runs the external Lean environment checker.

## Module map

- `Basic`, `Incidence`, `Residual`, `Extension`: Latin rectangles, residual
  matrices, and exact extension counts.
- `Switching`, `Regression`, `OneStep`, `OneStepRigidity`: fixed-anchor
  switchings, exchangeable-pair regression, and one-row estimates.
- `Permanent*`, `Gamma*`, `HardCore*`, `Matching*`: permanent identities,
  Gamma averaging, and convergent matching expansions.
- `Cluster*`, `Partition*`, `GraphExponential`, `ConnectedPartitionFormula`,
  `ConnectedExcessExpansion`: moment--cumulant and connected-partition
  combinatorics, grouped by incidence excess.
- `SharpPartitionWeight`: the paper's sharp one-partition recurrence and
  normalized fixed-excess pair bound.
- `Truncation*`, `PositiveExcessTruncation`, `PaperPositiveExcessBounds`,
  `PaperAdaptiveTruncationBridge`, `CycleTail`: admissible cutoffs, the coarse
  and literal sharp positive-excess sums, their adaptive uniform little-o
  endpoint, and the adaptive cluster/cycle-tail estimates.
- `CycleSector`, `AlternatingOrbit`, `AlternatingCycleCount`,
  `MatrixCycleTensor`, `ZeroExcessCycleContribution`: the exact zero-excess
  alternating-cycle sector, including its count and matrix-trace contraction.
- `FixedTClusterIdentity`, `FixedTErrorAssembly`,
  `ExactFixedTDecomposition`, `ConnectedPrefixIdentity`: exact fixed-scale
  identities, the finite cycle/positive-excess split, and error bookkeeping.
- `PermanentLogApproximation`: the unconditional logarithmic small-line
  permanent theorem.
- `ResidualTruncation`, `ResidualFixedTAssembly`: specialization to residual
  matrices of sublinear Latin rectangles.
- `ResidualPermanentLog`, `PointwiseResidualPermanent`: the exact and
  quantitative pointwise residual-permanent formula.
- `Normalization`, `Enumeration`, `OneStepEnumeration`,
  `SublinearAsymptotic`, `SublinearRates`, `SublinearFixedT`: the exact
  enumeration telescope and uniform refined/coarse rates.
- `MainTheorem`: the unconditional final enumeration theorem.
- `PaperEndpoints`, `PaperBridges`: literal paper notation for the variance,
  fourth moment, line/operator norms, determinant remainder, and unconditional
  one-row rigidity and ratio statements.
- `NormalizationComparison`, `SmallHeightChecks`,
  `PaperSmallHeightExpansion`: the LLW comparison, exact height-zero/one/two
  checks, and the displayed height-two `O(n^-5)` expansion.
- `PaperHeightThreeCheck`, `PaperHeightThreeComputation`: the exact
  derangement/permanent identity for `L(3,n)` and the proved Ryser
  inclusion--exclusion representation, together with proved exact values
  `rectangleCount_three_three` through `rectangleCount_three_eight`.

The height-three computation is proved entirely in Lean: the development
establishes the Ryser identity, compresses the calculation by derangement
cycle type, and kernel-checks the six exact table values internally.

The umbrella module is `LatinRectangles.lean`.
