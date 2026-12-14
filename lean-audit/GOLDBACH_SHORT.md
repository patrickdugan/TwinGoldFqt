# Goldbach short-divisor transport and geometric source boundary

Base: cc67360badde4b47ad488996ca4b059d5f558693, successful full CI 49183419478 with 433 standard-only axiom reports. AGENTS.md absent from root and touched directories in that tree. This branch is intentionally independent of the pending FiberSpecialization repair.

## New short-divisor candidate

For T=2X^n+h with deg h<n and 2 nonzero in K, prove T != 0 and deg T <= n. The map B -> T-CB gives exactly the progression of monic degree-n polynomials modulo C, as proved earlier in GoldbachTransport. Omitted B not coprime to T map injectively to omitted monic partners not coprime to T: T-CB is congruent to -CB modulo T. The omitted Mangoldt weight is bounded by deg T <= n. Consequently the existing ShortProgression hypothesis for *arbitrary coprime residues* supplies the short inner bound and the same uniform delta/6 saving for the Goldbach short-divisor part against shortMain K n T. No new geometric progression theorem is required for this step; the old progression hypothesis still must be instantiated.

Four new Lean report targets; 437 total. Candidate, fresh CI required.

Independent finite regression extends the existing reflected-progression enumeration to check noncoprime omitted partners and 0 <= omitted weight <= n, for all enumerated T and C, including C=1. Exact JS isolate output:
```json
[
  {
    "p": 3,
    "targets": 120,
    "divisorTerms": 546,
    "progressions": 11010,
    "constantModuli": 120,
    "dropChecks": 11010,
    "positiveDrops": 432,
    "maxDrop": 4
  },
  {
    "p": 5,
    "targets": 155,
    "divisorTerms": 585,
    "progressions": 20305,
    "constantModuli": 155,
    "dropChecks": 20305,
    "positiveDrops": 430,
    "maxDrop": 3
  },
  {
    "p": 7,
    "targets": 56,
    "divisorTerms": 161,
    "progressions": 2849,
    "constantModuli": 56,
    "dropChecks": 2849,
    "positiveDrops": 105,
    "maxDrop": 2
  }
]
```
Replay: node lean-audit/resultant_check.js.

## Source-matching audit for the remaining geometry

Inspected pinned external AxiomMath/LeanEval-solutions at 88fe48fb09ede5083add0877f1b2247f68c7a5dd, stacks/LeanEval/Chowla/ChowlaDraft. In ShortInterval/Statement.lean, quadraticShortCharacterSum_le requires E monic, squarefree, a nontrivial quadratic MulChar that is SquarefreeQuotientPrimitive, and t <= deg E. It bounds the unnormalized short sum by 2*(sqrt(q)+1)*choose(deg E-1,t)*q^(t/2). This does not directly construct the local-product restricted/full degree arrays in RegularFiberCharacterGeometry, which allow multiple distinct shifts per residue field, coinciding shifts and zero gates. RestrictedCharacterSums.lean, exists_restricted_character_product, requires pairwise coprime residual moduli R_i/gcd(R_i,U); actual long fibers can share primes. CanonicalFiberCharacter.lean gives a single-family canonical character on a monic derivative fiber; it is not a two-family overlapping-prime comparison. All such conditions require source-matched adapters or a general affine-arrangement comparison. Main.lean theorem_1_1 is fixed-shift asymptotic with a Big-O constant possibly depending on h, and does not establish the uniform-in-shift result. Source inspection only, no compilation or axioms audit of external development.

The Goldbach long slope-minus-one estimate and Goldbach Euler main-term transport for the full degree-n target remain open. The existing Euler uniformity proof assumes deg shift<n; it must be audited at deg T=n before reuse. The short-divisor theorem is conditional on ShortProgression and on the stated target convention. No claim of unconditional theorem verification or author notification.

Local lean/lake absent and git ls-remote fails DNS; no standalone git bundle. Use the commit-pinned branch and runner. Original manuscript unchanged.
