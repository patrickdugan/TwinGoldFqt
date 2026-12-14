# Reflected Goldbach long arithmetic candidate

Base 89862a8c11795b3e0f7904780d1259033a38dad3. The actual factorization is T-BC=QZ, where T=2X^n+h. On an eligible pair (B,Q), solve Qv+Bu=T, deg u<deg Q, using the verified base-point solver with -B. Then C=u+QW and Z=v-BW with monic W of degree j-k. Both C and Z are monic because QZ=T-BC and the leading coefficient of T is two. The lower branch uses mu(Q); the upper branch uses mu(Z). All filters concern the full target T. No derivative-fiber cancellation is asserted. Seven candidate reports (466 total after the 459 assembly candidate).

## Pointwise geometry route

For the reflected second factor, use the already verified fiber_mobius_shifted_product with A=B, u=v, W0'=-W0, Z'=-Z. It requires monic A and resulting f, but does not require monic W0 or Z. Since p is odd, (-Z)^p=-Z^p. The second Wronskian is B v' - B' v - B^2 r, and its local normalized character is evaluated at -Z. Thus no nonmonic-resultant generalization is required. Extend the existing pointwise identities with this sign, the full-target gates, and a proof of coprimality of each coefficient/base pair. The degree bounds and derivative-bin estimates must be checked at deg T=n (most arithmetic estimates allow degree <=2n). Distinct geometric evaluation points retain Vandermonde rank; coincident points require merged puncture labels and correct Kummer monodromy. This does not itself prove the cohomological comparison.

## Independent replay

[
  {
    "p": 3,
    "targets": 120,
    "degreeTerms": 228,
    "blocks": 2904,
    "fibers": 12120,
    "weights": 45108,
    "upper": 840,
    "zeroRemainders": 4,
    "split": 120
  },
  {
    "p": 5,
    "targets": 155,
    "degreeTerms": 280,
    "blocks": 5610,
    "fibers": 19810,
    "weights": 99050,
    "upper": 2755,
    "zeroRemainders": 3,
    "split": 155
  },
  {
    "p": 7,
    "targets": 56,
    "degreeTerms": 56,
    "blocks": 406,
    "fibers": 994,
    "weights": 6958,
    "upper": 56,
    "zeroRemainders": 2,
    "split": 56
  }
]

Exact polynomial arithmetic and direct factorization over small prime fields. Every full target in the enumerated boxes, including zero remainder, was checked. Both branch weights, the affine bijection, reflected Wronskian, derivative partition, and complete short/long split were tested. This is finite regression, not geometric evidence. Replay node lean-audit/goldbach_long_check.js.

Lean/Lake unavailable locally. No standalone git bundle due to GitHub DNS failure. Fresh remote CI required. Original manuscript and upstream draft head unchanged.
