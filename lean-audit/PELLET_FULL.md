# Pellet and resultant full candidate

Based on the fully green signed Euler branch c36ea09928ad965b11542c95e18aae05748aa38d, CI 49178140794, PASS 377 axiom reports. The main upstream draft branch d08601120f3a84cc3f5ae5d533ac1899397aadd4 independently passed CI 49178065011, PASS 365 axiom reports. No toolchain change. The new branch preserves those baselines and merges the exact PelletCycles and repaired NormRootBridge/NormRootProduct candidates.

PelletDescent proposes eight more audited declarations. It proves the norm root product can be evaluated in any splitting field, comparing with its algebraic closure; realizes the root multiset by a numbering of the separable roots; evaluates the derivative at each numbered root using the pinned Mathlib lemma; pairs opposite ordered differences to give the exact sign and squared Vandermonde. It then attempts to construct PelletIdentity for normResultant from the actual splitting field, Frobenius orbit theorem and repeated-root branch. The parallel NormRootProduct module attempts to construct ClassicalResultantLaws by the full root product, including nonmonic factors, constants and common roots. No extra global axioms, sorry, or admit are proposed. These are proof scripts awaiting CI, not a verified Pellet completion.

Source modules and exact remaining statements are in PELLET_CYCLES.md and NORM_ROOT_BRIDGE.md. AGENTS.md absent. Prior NormRootBridge CI 49178487871 failed on three missing explicit arguments; repaired in 14567315155ee77bf468085929f8708aab63f222. No local Lean or Lake executable is available, and the shell cannot resolve github.com. No standalone Git bundle generated. The upstream PR stays draft; author notification remains withheld.

## Independent extension-field regression

Executed the same replayPellet function in this turn's JS isolate, with all assertions passing. Polynomial quotient-field norms are computed by local exponentiation; a separately constructed extension field enumerates every root and computes the derivative root product with multiplicities, squared Vandermonde, Frobenius permutation and its inversion sign. The extension test enumerates monics of degree 0 through 4 whose prime-factor degrees divide the extension degree. The reciprocity test uses separate deterministic pairs and retains leading coefficients. Counts include repeated evaluations of the same base polynomial in different splitting extensions, not unique global polynomials. No finite test is counted as a Lean proof.

```json
[
  {
    "p": 3,
    "m": 2,
    "modulus": [
      1,
      0,
      1
    ],
    "tested": 71,
    "squarefree": 32,
    "repeated": 39,
    "rootProducts": 71,
    "cycles": 71,
    "detSigns": 32,
    "pellet": 71,
    "reciprocity": 121,
    "shared": 60,
    "nonmonic": 121,
    "zeroDer": 4
  },
  {
    "p": 3,
    "m": 3,
    "modulus": [
      1,
      2,
      0,
      1
    ],
    "tested": 67,
    "squarefree": 40,
    "repeated": 27,
    "rootProducts": 67,
    "cycles": 67,
    "detSigns": 40,
    "pellet": 67,
    "reciprocity": 121,
    "shared": 60,
    "nonmonic": 121,
    "zeroDer": 4
  },
  {
    "p": 3,
    "m": 4,
    "modulus": [
      2,
      1,
      0,
      0,
      1
    ],
    "tested": 89,
    "squarefree": 50,
    "repeated": 39,
    "rootProducts": 89,
    "cycles": 89,
    "detSigns": 50,
    "pellet": 89,
    "reciprocity": 121,
    "shared": 60,
    "nonmonic": 121,
    "zeroDer": 4
  },
  {
    "p": 5,
    "m": 2,
    "modulus": [
      2,
      0,
      1
    ],
    "tested": 391,
    "squarefree": 236,
    "repeated": 155,
    "rootProducts": 391,
    "cycles": 391,
    "detSigns": 236,
    "pellet": 391,
    "reciprocity": 180,
    "shared": 73,
    "nonmonic": 180,
    "zeroDer": 1
  },
  {
    "p": 5,
    "m": 3,
    "modulus": [
      1,
      1,
      0,
      1
    ],
    "tested": 366,
    "squarefree": 271,
    "repeated": 95,
    "rootProducts": 366,
    "cycles": 366,
    "detSigns": 271,
    "pellet": 366,
    "reciprocity": 180,
    "shared": 73,
    "nonmonic": 180,
    "zeroDer": 1
  },
  {
    "p": 7,
    "m": 2,
    "modulus": [
      1,
      0,
      1
    ],
    "tested": 1317,
    "squarefree": 918,
    "repeated": 399,
    "rootProducts": 1317,
    "cycles": 1317,
    "detSigns": 918,
    "pellet": 1317,
    "reciprocity": 180,
    "shared": 67,
    "nonmonic": 180,
    "zeroDer": 1
  }
]
```

Replay: `node lean-audit/pellet_extension_check.js`. The new workflow also runs it. In total 2301 Pellet/root-product/cycle cases (1547 squarefree, 754 repeated), 903 separate reciprocity cases (393 shared-factor cases). The test uses prime fields F3/F5/F7 and six extension configurations. Full CI remains necessary.

## Initial CI diagnostics

The first standalone cycle run 49179103854 failed on an incorrectly parenthesized permutation power and missing DecidableEq for its root-set sign statement; the same-cycle rewrite was a dependent failure. The generic sign/orbit lemmas, root action, actual minimal-polynomial membership and realization, and repeated-root formula had clean partial reports. The repair from 8beb52d48b6c30abe4d6cc0617c038f540e77f1c is incorporated. Separately, the repaired NormRootBridge/NormRootProduct build step succeeded in 49179338463; its explicit allowlist audit was in progress at inspection. The independent extension-field enumeration step passed in 49179750007. This candidate needs a full new CI run before declaring Pellet complete.

## Cycle transport repair

Standalone norm-resultant run 49179338463 passed fully: 337 standard-only reports (4 NormRootBridge and 10 NormRootProduct). The actual resultant reciprocity and ClassicalResultantLaws are now audited. Standalone cycle run 49179847188 exposed one remaining source error in the orbit-to-Frobenius direction: a beta-redex in the equality returned by the Frobenius generator bijection prevented rewriting. Normalize that equality with `change` and apply congrArg to evaluation. The mathematical statement remains unchanged. The separate residue-character transport candidate 8a0ee634fa7f7c1e0ef7906dca874730886f0cec has been submitted for CI 49180368528. The largest full green combined development before Pellet remains 377 reports (49178140794).

## Descent repair and verified local transport integration

Run 49180489184 compiled PelletCycles and printed all twelve standard-only reports, including the actual Frobenius-cycle correspondence and conditional Vandermonde-to-Mobius theorem. It failed in PelletDescent: an incompatible manually installed scalar tower on the algebraic closure and three unparenthesized finite-product summands, with dependent square-product failures. This repair uses the existing AlgebraicClosure algebra and scalar tower instances, parenthesizes the summands, and replaces the ambiguous product-square rewrite by two explicit finite product identities. The statement pellet_norm_proved is unchanged. Its clean proof is not claimed before CI.

The local transport module from 8a0ee634fa7f7c1e0ef7906dca874730886f0cec passed full CI 49180368528 (343 reports, six new reports standard-only on the independent norm branch). Its source is included verbatim here, with the audit workflow extended to check it. The combined expected count is 417. Existing 377-report signed Euler and 337-report norm reciprocity baselines remain verified; the 391-report main integration is still being audited. No local Lean build or standalone bundle. No author notification or change in draft status.

## Last finite-product parser repair

Run 49181249534 failed on a single remaining unparenthesized summand in the nested derivative-root product at line 125. Its scalar tower, root-multiset transport and derivative evaluation repairs printed clean reports; the three downstream PelletDescent reports retained recovery sorryAx because of that parser error. Parenthesized the remaining summand. The main Euler/resultant integration 598ddd55ff1174786605e1f2c1e7bb75874e8be8 has now passed full CI 49180581150 with 391 standard-only reports. Local transport separately passed 343 reports (six additional declarations). The full Pellet proof still needs a green audit. No statement changed.

## Off-diagonal decidability repair

Runs 49182384319 and 49182423864 passed independent enumeration but failed in the same single off-diagonal product conversion. The actual finite products have identical index sets; the pinned Mathlib lemma uses LinearOrder.toDecidableEq where the target uses instDecidableEqFin. The repaired proof explicitly transports across equality of the erase finsets via extensionality, rather than relying on definitional equality. All 16 FiberPointwise declarations printed standard-only reports in 49182423864, although the combined job failed because PelletDescent remained broken. No count is added until a fresh full audit succeeds. No mathematical statement changes.
