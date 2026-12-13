# Signed Euler box continuation

Last fully audited baseline: 285f83ee691abc4e5a8b2ef5ca9023dc5ad7b5e1, run 49174320649. Read the actual decoded log: PASS: 323 axiom reports, including all 8 SingularConvergence reports, 10 GoldbachTransport reports, 12 NormResultant reports and 8 FiberRealization reports. All are standard-axiom reports; explicit conditional hypotheses remain. The count supersedes 279. AGENTS.md absent at the repository root and the two touched directories.

Concurrent pushes changed the active audit branch twice while working on finite majorants. Alternate commits 7fdc43cc and 422b6082 were rejected at the ref update and overlap the newer live EulerMajorant/EulerDecay implementation. Preserve that implementation and avoid force pushes. This branch starts at 36d14ca12bc8a74c67c403505a27795861ff9d4f, whose CI 49176513532 was in progress at inspection. The prior 49176198058 failed on finite product elaboration, local power inequality, commutativity and an abs delimiter. The repairs are already present in the live parent. EulerDecay also proposes weightedSummable and weightedUniform; do not count them before CI.

## New mathematical work

EulerValueBox supplies 12 candidate audited declarations: prime-power factor multiplicities, uniqueness of finite prime exponent vectors, support, signed finite box equality, coverage of low-degree monics, signed degree grouping, and the quantitative tail. Let T contain all monic primes through degree M, and N >= M. The exact finite box contains the monics of degree <= M, plus only monics of degree > M. Put t=q^(-1/2). The verified arithmetic identifies b_j with the signed q^(-j)-weighted monic sum. Hence the absolute difference between the signed box and the cumulative sum through M is bounded by

    t^(M+1) * exp(4 sum_P monicDecay(t/q)(P)) * 2^omega(h).

The proof uses the finite absolute majorant on the arbitrary finite set difference, not an asymptotic assumption. It allows N to tend to infinity independently of M for fixed T. This simplifies the remaining limit argument: let N→∞ first, obtaining the finite singular-factor product, then take a cofinal sequence of T containing all primes through M and let M→∞. The existing convergent singular product and absolute coefficient convergence should identify sum b_j with singularSeries. Finish with Abel summation and the derivative boundary term tending to zero. None of these final limit statements is declared proved here.

## Reproducibility

Copied exact rational replay from 7967a20e0535d00c4ec3cb1232bce2ad1f1a486b. This turn ran the exact script in the working container: F5 25/25 checks, F7 25/25 checks. git hash-object matched the remote checker blob e1cf357da13738fc25ef596bcd5df2e75dbb91d8. The workflow includes the checker and the new module. New Lean declarations await CI. No local Lean or Lake; shell git ls-remote fails with Could not resolve host: github.com. No standalone Git bundle generated.

This is a separate branch to avoid disrupting the concurrent live audit. No changes to upstream manuscript, draft readiness, or author notification. Geometry, Pellet/resultant descent and Goldbach slope-minus-one comparison remain outside this branch's claim.

## Follow-up and exact signed-box replay

Merged the live audit parent ab1957d95731c4482e226c4ea2233ac9e3bd0237 to preserve its latest compiler repairs without rewriting either branch. Applied the explicit Fin.sum_univ_eq_sum_range arguments and spacing fix in the signed module. Added a separate actual exponent-vector enumeration, with exact modular polynomial multiplication and rational weights. The rational test uses t=1/2 and tail ratio 1/(q*t), which is the general ratio; the proposed Lean tail specializes to t=q^(-1/2). All 120 additional checks passed (F5, exponent caps 1 and 2: 32 and 243 vectors per target; F7: 128 and 2187 vectors per target, five targets each). The earlier 50 checks also passed. Exact executed script Git blob: 4d8a7de12d5ce79bbab878ef7200e0238b782e47. No new Lean verification is claimed until the branch CI completes.

The active branch moved again to bde774865072e92803fc6737ebbc13e4c8ee9d26. Its repairs are included as a second parent, rather than overwriting the live branch. The signed-box module is an independent alternative proof of the tail; the active branch also has EulerBoxes.lean, which overlaps the finite signed sum but follows a different route to the infinite identity. Retain the exact replay and use whichever proof path compiles. The executed checker byte-for-byte hash is the acceptance check.


## Quantitative tail compilation repair

Run 49177053549 failed in two subtype product conversions in EulerValueBox, and in the older EulerBoxes dependency. The independent arithmetic step including 170 rational checks passed on the GitHub runner. Nine of the 12 signed-box reports were standard-only in the failed build. The two errors are repaired with explicit Finset.prod_attach applications, preserving the exact statements. The live main branch d08601120f3a84cc3f5ae5d533ac1899397aadd4 is merged as a second parent. It contains the newer EulerBoxes and EulerEvaluation repairs; this branch's quantitative comparison is additional, not needed by the main Euler evaluation proof. Full fresh CI is required.
