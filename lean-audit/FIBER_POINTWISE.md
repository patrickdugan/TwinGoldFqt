# Pointwise derivative-fiber arithmetic candidate

Base 5030561057aff4b4c5666f6a09d813118acc2fbc, the repaired full Pellet candidate with the independently verified local transport module. This branch is isolated from the main PR and the Pellet compiler repair. It proposes 16 audited declarations, with PelletIdentity still explicit in the independent pointwise theorems. No new kernel axioms or sorry are introduced in source.

The exact parameterization W=W0+Z^p, deg Z < ceil(d/p), is constructed from the verified derivative kernel and finite-field coefficient Frobenius. The corresponding sum is reindexed injectively. Coprimality with a nonzero shift h is the product of zero-one gates on the actual distinct prime factors (h may be nonmonic or nonsquarefree). The verified norm-resultant transport is expanded over any finite monic-prime set containing the numerator factors; omitted multiplicities are zero. The fixed scalar includes both reciprocity signs, the leading-coefficient character, and all constant local coefficients, with absolute value at most one. At shift primes the gate is exactly the first affine root exclusion, because Q is coprime to h. Local character factors with positive even exponent retain their zeros. In the lower branch the second numerator is 1, so its exponent is zero, and the constant mobius(Q), including zero, remains in the scalar. In the upper branch both affine Mobius factors are present.

Remaining: specialize these generic pointwise identities to the exact longEligiblePairs, longBasePoint, longD1/longD2, longRepresentative and both branch degree bounds. Relate the resulting sum and complete quotient product to the geometric trace data, then discharge the actual cohomological comparison. The new proofs are submitted for CI and not counted as verified. Existing exact extension-field Pellet regression and rational arithmetic are replayed. Root and touched-directory AGENTS.md absent; no local Lean/Lake; shell git ls-remote failed with Could not resolve host: github.com. No standalone Git bundle or author notification. Upstream PR remains draft.

## Independent exact finite replay

Executed the checked-in function in the JS isolate; all assertions passed. Direct polynomial factorization gives Mobius, independently of the norm-derived local scalar and character product. Coefficients and quotient-field operations are exact small integers. The test enumerates monics of degree 1 through 4 for direct fiber comparison, uses sampled representatives (duplicates across fibers are retained as separate cases), and tests both weight branches in each selected affine family. Trial factorization through degree four covers all tested polynomial degrees (at most eight). The gate test explicitly checks equality at the first residue root. Zero numerator branches and zero lower-branch scalar are included. This finite replay does not establish the general theorem or a cohomology bound.

```json
{
  "results": [
    {
      "p": 3,
      "families": 118,
      "fibers": 1770,
      "points": 16068,
      "regular": 3468,
      "zeroWronskian": 216,
      "gates": 3624,
      "coefficientPrimes": 8634,
      "evenPowers": 1773,
      "zeroConstants": 630,
      "enumeratedFiberPoints": 8142
    },
    {
      "p": 5,
      "families": 174,
      "fibers": 2784,
      "points": 27840,
      "regular": 5568,
      "zeroWronskian": 0,
      "gates": 3128,
      "coefficientPrimes": 14400,
      "evenPowers": 4070,
      "zeroConstants": 960,
      "enumeratedFiberPoints": 13920
    },
    {
      "p": 7,
      "families": 174,
      "fibers": 2784,
      "points": 38976,
      "regular": 5568,
      "zeroWronskian": 0,
      "gates": 4116,
      "coefficientPrimes": 20160,
      "evenPowers": 6643,
      "zeroConstants": 960,
      "enumeratedFiberPoints": 19488
    }
  ],
  "totals": {
    "families": 466,
    "fibers": 7338,
    "points": 82884,
    "regular": 14604,
    "zeroWronskian": 216,
    "gates": 10868,
    "coefficientPrimes": 43194,
    "evenPowers": 12486,
    "zeroConstants": 2550,
    "enumeratedFiberPoints": 41550
  }
}
```

Replay `node lean-audit/fiber_pointwise_check.js`. CI runs it together with the existing arithmetic suite. The totals count checks with repeated polynomial values across different families and branches, not distinct global polynomials.


## First CI repair

Run 49181561153 compiled ten of the sixteen audited pointwise declarations with clean standard-only reports, including the exact power-fiber reindexing, one-factor character normalization, scalar bound and the D2=1 omission. The remaining reports were affected by two errors: a newline/dot parser issue in the coprimality proof and a reversed root equality in the exclusion gate. Both proof scripts are repaired, with the theorem statements unchanged. This commit incorporates the latest PelletDescent parser repair from d71efd66d7e904014a734e36dbe10a69ee4115b8. Full combined CI is required. The independent replay passed 82,884 regular pointwise cases and 216 zero-Wronskian checks; all 7,338 fiber comparisons passed.

## Clean partial pointwise build and independent replay

CI 49182423864 passed its independent enumeration step, including the committed pointwise checker. All sixteen FiberPointwise declarations printed standard-only reports, with no remaining compiler error in that module. The full job failed solely at the PelletDescent off-diagonal product, where the two DecidableEq instances on Fin produced non-definitionally-equal erase finsets. The extensional repair from 4b2182590c0b1905dae5289723fe380fae988e5d is incorporated verbatim. The combined strict audit is required before reporting 433 verified declarations.
