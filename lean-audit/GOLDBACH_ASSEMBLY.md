# Goldbach end-to-end conditional assembly candidate

Base bbd75e3418792ec0caf6f1c4ca76388755829596 repairs both Euler compiler mismatches from run 49191191108 by declaring the weighted-uniform degree variable as Nat (the untyped binder was inferred as Real). Fresh run 49207922197 must pass before the Euler transport is counted as verified.

This module adds the exact short/long split for the *coprime* Goldbach correlation, and absorbs the diagonal deletion (at most n^2) and proper-prime-power correction. It defines the actual slope-minus-one long-divisor input and proves a candidate conditional count with uniform error C q^((1-c)n)/n^2 for c=min(delta/6,d/2,1/16). The singular series is evaluated at T=2X^n+h. Both n>0 and the arbitrary remainder h in residues(n) are explicit, so h=0 remains included. The short progression and long-divisor estimates are separate explicit assumptions. No new axiom or placeholder is intended. All eight new axiom reports require CI; 459 total expected.

The author notification gate remains closed. See INTEGRATED_GOLDBACH.md for independent arithmetic replay and geometry boundaries. Lean/Lake/elan absent locally; direct git DNS fails with Could not resolve host: github.com. No standalone git bundle.
