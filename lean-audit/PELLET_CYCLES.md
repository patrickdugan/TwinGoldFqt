# Pellet cycle bridge

Parent d08601120f3a84cc3f5ae5d533ac1899397aadd4 passed CI 49178065011, including 365 standard-only axiom reports. The entire EulerCoefficientInput is now constructed from finite-field arithmetic and absolute summability. The main draft branch is left intact. Root and touched-directory AGENTS.md were absent.

The new PelletCycles module proposes twelve audited declarations. It constructs the root-set action directly from Polynomial.rootSet_mapsTo; uses Frobenius generating the finite-field automorphism group and Normal.minpoly_eq_iff_mem_orbit to identify the orbit relation; and realizes each monic irreducible factor as a minimal polynomial of an actual root. It counts fixed points as cycles, using the pinned permutation cycleType lemmas. The resulting sign relation and the earlier verified Vandermonde theorem give the squarefree Pellet step conditional on one exact descent equality. The repeated-root branch is reduced unconditionally to the already verified normResultant_repeated_factor.

Source guidance: AxiomMath/LeanEval-solutions, pinned 88fe48fb09ede5083add0877f1b2247f68c7a5dd, ChowlaDraft/FrobeniusFactorOrbits.lean and PermutationSignOrbits.lean. The proof scripts use the old Mathlib signatures (e.g. Splits (algebraMap K L) f, explicit root-set restriction), rather than importing or claiming verification of the newer development.

Outstanding exact bridge: for a squarefree monic f and enumeration r of all roots in a splitting field, prove that the signed derivative norm-resultant maps to det(vandermonde r)^2. The norm-to-root-set product candidate is on research/lean-norm-root-bridge. Derivative evaluation at a root and the finite off-diagonal product can use pinned Mathlib's aeval_root_derivative_of_splits and prod_prod_Ioi_mul_eq_prod_prod_off_diag. Resultant reciprocity also requires the root multiset (including multiplicities and the leading coefficient). No assumed final Pellet identity is used; the descent equality is an explicit remaining hypothesis.

New Lean proof scripts are pending CI; no increase to the 365 audited count is claimed. Existing independent arithmetic is replayed by the workflow. No local Lean/Lake or standalone bundle. The upstream draft and withheld author notification remain unchanged.

## First CI repair

Run 49179103854 failed at the parsing of the power of the permutation and the missing DecidableEq instance on the root-set sign statement; the same-cycle rewrite failure was downstream of the parse error. Seven of the 12 printed reports were standard-only, including the generic orbit-cardinality and sign lemmas, root action, Frobenius evaluation, minimal-polynomial membership and realization, and the repeated-root Pellet branch. Fixed the power application parentheses, made the sign statement's decidability explicit, and retained the exact mathematical hypotheses. Recheck is required; no failed module counts as fully verified.
