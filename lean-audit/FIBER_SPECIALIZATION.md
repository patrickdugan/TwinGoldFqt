# Actual long derivative-fiber character comparison

Parent cc67360badde4b47ad488996ca4b059d5f558693 incorporates the off-diagonal erase-finset extensionality repair. The prior full pointwise CI 49182423864 had all sixteen standard-only partial reports and a successful independent arithmetic step, but failed solely in PelletDescent. Main baseline 598ddd55ff1174786605e1f2c1e7bb75874e8be8 passed the full 391-report audit. AGENTS.md absent in root and the touched directories.

This branch proposes ten further audited declarations. The actual long degree indices and eligible pairs are used to specialize the generic pointwise theorems to the chosen derivative representative, both affine degrees, fixed numerators and coprime intercepts. The constant is explicitly constructed in each divisor branch and bounded by one. The normalized derivative sum is exactly this constant times the normalized sum on polynomials of degree below ceil(d/p). The local residue function is defined on the full quotient, and the complete CRT weight agrees with its restriction to the low-degree polynomial space. The full quotient average equals the existing actualCompleteProduct. No independence or cohomology estimate is assumed in these arithmetic identities beyond the explicitly named PelletIdentity.

RegularFiberCharacterGeometry specifies the outstanding geometric packet for these two concrete averages, before multiplying by the arithmetic scalar. Its weight and low-degree agreement conditions are explicit. The adapter constructs the older RegularFiberTrace from this packet by multiplying each degree component by the fixed scalar, and the final adapter uses the proposed Pellet theorem. This is a sufficient geometric hypothesis; no claim that the source paper supplies it has yet been audited. In particular, the new packet conditions remain assumptions, and the Proposition 1 geometry and slope-minus-one Goldbach transport remain separate.

New scripts await CI. No additional verified declarations counted yet. Independent arithmetic replay remains in the workflow, including the 82,884 regular pointwise checks, 216 zero-Wronskian checks, and 7,338 fiber comparisons. No local Lean/Lake or standalone Git bundle available. Keep the original manuscript unchanged, upstream PR draft, author notification withheld.


## Independent actual-index and CRT regression

Executed the exact checker in the JS isolate. It uses the manuscript's long cutoff floor(101*n/200), n=2,3,4, all l and eligible j, both divisor branches, six shift candidates (including repeated and nonmonic shifts where admissible), and deterministic samples of at most three eligible B,Q pairs and derivative fibers per block. The unique bounded intercept is solved by direct enumeration. Every selected derivative fiber is compared against its entire direct enumeration. Complete quotients are exhaustively checked when their cardinality is at most 625. The CRT tuple map is checked for injectivity and exact cardinality; complete and product means are compared using integer numerators with the same denominator. The checker shares polynomial arithmetic with the independent pointwise suite; its direct factorization weights and tuple enumeration test the specialization and do not establish geometric claims.

```json
{
  "result": [
    {
      "p": 3,
      "blocks": 230,
      "lower": 138,
      "upper": 92,
      "fibers": 586,
      "regular": 538,
      "zero": 48,
      "points": 1830,
      "complete": 502,
      "completePoints": 28026,
      "emptyModulus": 6,
      "nonmonicShifts": 69,
      "repeatedShifts": 34,
      "zeroScalar": 29
    },
    {
      "p": 5,
      "blocks": 296,
      "lower": 172,
      "upper": 124,
      "fibers": 756,
      "regular": 756,
      "zero": 0,
      "points": 3780,
      "complete": 448,
      "completePoints": 117800,
      "emptyModulus": 0,
      "nonmonicShifts": 97,
      "repeatedShifts": 46,
      "zeroScalar": 36
    }
  ],
  "totals": {
    "blocks": 526,
    "lower": 310,
    "upper": 216,
    "fibers": 1342,
    "regular": 1294,
    "zero": 48,
    "points": 5610,
    "complete": 950,
    "completePoints": 145826,
    "emptyModulus": 6,
    "nonmonicShifts": 166,
    "repeatedShifts": 80,
    "zeroScalar": 65
  }
}
```

Replay: `node lean-audit/fiber_specialization_check.js`. All assertions passed in this finite replay. Counts are evaluations across sampled blocks, not unique polynomials. CI on the new commit is required.

## CI continuation: 2026-12-14

- 49183368500: repaired Pellet build and axiom audit passed.
- 49183419478 at cc67360badde4b47ad488996ca4b059d5f558693: combined full build, independent arithmetic and all 433 standard-only axiom reports passed. This is the verified pointwise branch; the upstream draft still points to the earlier 391-report baseline.
- 49183904432 at 7fcd92491e96383dff46c930743a8bdba788169b: finite arithmetic passed. Lean failed in FiberSpecialization lines 111–112 (classical versus supplied decidability for the polynomial image and filter) and 306 (rewrite under applied lambdas). The two recovery sorryAx reports are invalid as certificates.
- This repair extracts a general derivative-fiber point theorem outside the character section's DecidableEq K scope and uses congrArg for the scaled low-degree match. It adds one explicit axiom-report target (444 total). Both fixes are pending fresh CI; no geometric assumption has been discharged.

The local environment has no lean or lake; git ls-remote fails with Could not resolve host: github.com. Remote commit and runner are the reproducibility path for this repair. A standalone git bundle has not been generated.
