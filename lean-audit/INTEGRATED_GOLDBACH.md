# Integrated conditional audit and degree-n Goldbach Euler candidate

Pinned green inputs: fiber specialization d8c3a225d4ae9a9917f8e2a98052c3b534d06c8c (run 49188266631, 444 reports) and Goldbach short 4c3c848a56cccd509d49390d5a1a2907a9d12aa1 (run 49188719751, 437 reports). Both full builds, independent finite replay and strict standard-only axiom checks passed. Their merge base is cc67360badde4b47ad488996ca4b059d5f558693 (433 reports). The PR baseline 598ddd55ff1174786605e1f2c1e7bb75874e8be8 (391 reports) shares the identical NormRootBridge and NormRootProduct blobs. All its source is preserved, and its updated tail/verification documents are retained. The new branch preserves all three histories, leaves the upstream draft ref untouched, and combines both regression suites. AGENTS.md absent in the source trees.

## New Euler transport
The existing two_pow_prime_count_uniform already accepts nonzero h of degree at most 2*n. The weighted derivative sum proof therefore works for every nonzero h of degree <= n. The HasSum identity and summability are already valid for every nonzero h. With k=cutoff(n)+1 >= n/2 the tail bound is A q^(n-k/4+n/32) <= A q^(15n/16). Apply this directly to T=2X^n+h, using goldbach_target_properties (nonzero and degree <= n). The singular factor is evaluated at T, not the remainder h. This adds three candidate reports; total expected 451 (448 from the two green branches combined). New Lean CI is required. No claim that the candidate compiles until verified.

## Remaining source-matching gates
- Proposition 1 geometric trace inputs.
- General overlapping-prime affine-arrangement comparison for the actual restricted and complete CRT character means.
- Slope-minus-one Goldbach long-divisor geometry.
- End-to-end Goldbach assembly and independent semantic audit.

A primitive multiplicative character on a squarefree quotient cannot simply substitute for a product of multiple translated local characters over the same residue field. For instance over F5, chi(z)*chi(z-1) vanishes at both 0 and 1; a nontrivial quadratic character on F5 composed with a nonconstant affine map has exactly one zero. Even exponents and explicit coprimality gates also preserve zeros. This is an elementary obstruction to that particular reduction, not a disproof of the manuscript or of a more general sheaf argument.

Reproduce: clone the branch, run the seven independent checkers from .github/workflows/lean-audit.yml, lake build, then recheck each module and run check_axioms.py as in the workflow. Local Lean and Lake unavailable. Shell git ls-remote failed: Could not resolve host: github.com. No standalone git bundle; remote commit and tree serve as the pinned source checkpoint. No author notification or upstream PR branch change.
