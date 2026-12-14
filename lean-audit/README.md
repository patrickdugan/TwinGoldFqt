# Conditional Lean audit (draft)

Source: Jared Duker Lichtman, *A short proof of the twin prime and Goldbach conjectures over F_q[T]*, upstream commit 67d6ad6bf08ec995e388916cc9f79ba55e717019, PDF git blob 4a61c812473e5639a8a7a91c7c482e97a6eceb21. Mathematical transcription was reviewed against the six-page Hexagon v1 rendering (https://hexagonmath.org/pdf/2612.01398v1); identity of the rendered publication and the GitHub PDF bytes has not been established. The original PDF and README are untouched.

**Draft under mathematical review.** The current [source ledger](TGFQ-ASTRA-01.md) records the exact field hypotheses, uniform conclusions and remaining proof inputs. A standard-only axiom report does not discharge the hypotheses of a theorem. The notes below the reproduction instructions record earlier stages of the audit.

## Reproduction

Use the checked-in Lean 4.35.0 toolchain and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. These match the pinned LeanEval Chowla project. From the repository root with Python 3, Node and Lean available, run

```sh
lake exe cache get
bash lean-audit/reproduce.sh
```

The cache download is optional. The replay checks the original PDF, runs the finite enumerations, builds the project, rechecks each module and verifies each printed axiom report.

The optional [LeanEval bridge](TGFQ-ASTRA-01.md#optional-leaneval-bridge) checks the external progression proof under the remaining interval Betti bound. It uses the same pinned compiler and a separate source inventory.

See the [averaged reduction](AVERAGED_PRIMITIVE.md#6-checked-reduction-and-its-exact-remaining-inputs) for the alternative long estimate and [the finite expansion](AVERAGED_PRIMITIVE.md#7-primitive-sums-on-both-sides) for the arithmetic proof. The [geometric integration](TGFQ-ASTRA-01.md#geometric-integration) describes the original import and the [public-module replay](TGFQ-ASTRA-01.md#public-module-replay) of the external proof. The default CI checks the Mathlib project and does not compile Stacks.

## Claim correspondence

| Paper location | Lean statement | Scope / open obligations |
|---|---|---|
| p. 3, pole argument | spectral_support, first_moment_bound | Finite complex exponential sums with common growth bound. Shift/subtract gives an alternative proof of spectral support; coefficient grouping, trace formulas, bound (4), and multiplicity bound are still inputs. |
| p. 4, Lemma 1 | hyperplane_betti_bound | Numerical Pascal recurrence and base cases; geometric deletion/restriction and generation by Kummer classes remain open. |
| p. 4, Lemma 2 | quadric_total_bound | Hockey-stick summation of section-wise bounds; generic flags, specialization/inertia injection, diagonal Kummer splitting and subset counting need formalization. |
| p. 5–6, Lemma 3 | trace_tail_bound | Cancellation of matching low-degree terms and bounding remaining signed traces; the actual finite field local means, cohomology comparison, weight estimates, and binomial-tail decay remain open. |
| p. 3, spectral sequence | commuting_scalars_zero | Scalar identity over Q only, not a construction of the Leray spectral sequence or an actual differential. |
| p. 1 and 5, cutoff | short_dimension_slack, long_dimension_slack | Exact floor and degree slack. |
| p. 6, derivative fibers | fiber_exponent_slack | Exponent arithmetic before absorbing sublinear errors. |
| p. 2, Prop. 1 | ShortProgression | Concrete statement only; ordered-root traces, boundary monodromy, unit-group spectral multiplicities, averaging, and exponential absorption need proof. |
| p. 4, Prop. 2 | LongDivisorEstimate | Concrete statement only; Pellet/resultants, local character means, derivative fibers, counting and absorption need proof. |
| p. 1–2, Theorem 1 | TheoremOne, theorem_one_of_inputs | Concrete weighted correlation and Euler factors. Conditional assembly uses the exact divisor split, aggregated short error, absorbed long error, and Euler-tail bound at a common positive exponent. These four inputs are not yet established. |
| p. 6, prime pairs | weighted_pair_count_of_inputs | Conditional weighted conversion using the proper-power error. Division by n², positivity, Goldbach variant and full uniform asymptotic remain open. |

## Priority semantic review

* Verify that coefficient enumeration exactly parametrizes monic degree-n polynomials, and primeDivisors, mobius, vonMangoldt and totient agree with their paper definitions. These correspondence proofs are outstanding. The singular series is an infinite product whose convergence must be proved. Mathlib's totalized product alone does not imply convergence.
* In (1), if a prime divides both F and h and both weights are nonzero, the two monic degree-n prime powers must be powers of the same prime, hence identical; h ≠ 0 rules this out. Formalize that argument instead of assuming coprimality for general F.
* Track the field hypothesis CharP K p, q = card K, p odd prime and q > (600 e p)^2 in every geometric interface. Track the stated value of delta and the exact exponent choices. The assembly theorem is intentionally field-agnostic because the four hypotheses carry the analytic work.
* Proposition 1 requires an s-independent constant for each fixed pair of residue classes, whereas the later progression estimate needs a constant depending only on q. The pole step is designed to remove dependence on the former constant.
* Lemma 2: verify the constructible sheaf argument proving the special stalk injects into inertia invariants. It is an actual mathematical obligation, not an instance of Pascal's identity.
* Lemma 3: verify mod-two relative cohomology, lifting via the multiplication-by-two sequence and the t-1 cutoff. The proof uses a finite common degree set and the same weight bound in each degree.
* Proposition 2: the derivative-fiber parameter is t = ceil(d/p). The product A on p. 6 ranges over primes NOT dividing Qh with odd valuation of D1. These signs/roundings were checked against the rendered pages, since text extraction can corrupt them.
* Check the summation and averaging constants carefully, including q^(o(n)) uniform in the shift. Do not introduce the desired final asymptotic as an assumed theorem.

## Next milestone

Build and fix elaboration, audit statements against the PDF, add mathlib-backed arithmetic correspondence lemmas, then replace the aggregated interfaces with smaller cited geometric and analytic assumptions. Record the axiom dependency graph and exact compiler output. A Goldbach corollary must explicitly use the leading-coefficient and shift transformations, rather than being inferred from the name of the paper.

## Second audit increment (2026-12-13)

The new Correspondence module attempts exact coefficient enumeration, the monic-degree membership equivalence, and cardinality q^n. Progression separates the two inputs of page 3: an arbitrary growth constant from the ordered-root cover, and an explicit trace expansion from the unit group with per-term weight at most n. Grouping equal eigenvalues, bounding the grouped mass, the binomial inequality and the averaging step are now independent proof targets. Absorption proves the general polynomial-factor estimate used in Section 1 and unweights the prime-pair estimate.

These additions require a successful CI run before being described as kernel-checked. Remaining inputs include the geometric construction of both traces, their matching in every extension degree, the Betti bound on the unit groups, the arithmetic mean identity, positivity and cardinality of the unit residue set, uniform rate for Proposition 1 at the manuscript's delta, the Euler tail and the proper-prime-power error. The long-divisor character-sum proof is still open.

The expanded first build (49099014826) successfully checked Correspondence and five of six reported Progression statements; Absorption and the mean identity had elaboration failures. This follow-up repairs those failures and adds a fail-closed standard-axiom report checker. See VERIFICATION.md for the exact tested revisions.

## Third audit increment: exact Proposition 1

Run 49099354213 passed all six baseline modules and 26 axiom reports. This increment adds a proposed conditional derivation of Proposition 1 at delta = log(sqrt(q)/(600 e p))/(2 log(q)), from five named inputs: equation (4) for the common extension trace, its unit-group eigenvalue expansion with multiplicity, its base-field identity, the mean identity, and the bound for the explicit missing weight. The field carries CharP K p and the numeric assumption p >= 3. The proof uses the coarser bound 2^(D+5n) <= 4096^D <= (600 e p)^D, justified by D >= 0.49 n; this avoids the fractional numerical inequality without changing delta. Polynomial absorption chooses a constant before n,g,a,b. Unit residue nonemptiness and totient >= 1 are proved separately.

Source pages 2–3 were visually checked against the Hexagon v1 rendering. The full arithmetic interpretation of the extension trace, the geometric derivation of equation (4), the Leray/Betti multiplicity argument, and the mean identity and missing-weight degree bound are open. The new module must pass CI before its proof scripts are claimed verified. The proof does not establish Proposition 2 or Theorem 1 unconditionally.

A follow-up MissingWeight module attempts to eliminate the last of these inputs via coprimality of distinct monic irreducibles and the degree of their product. Its final theorem uses FieldSizeHypothesis and CharP, leaving only the shared trace inputs and the concrete arithmetic mean identity. Compiler verification is recorded separately.

## Fourth increment: geometric trace boundary and Lemma 3 tail

The 40-report build at 8805039a2d43558498e7883ada8cca55930aecd7 passed. In this increment, TraceInterfaces separates the two trace formulae into finite eigenvalue packets indexed by individual residue classes. Root weights and high-degree agreement are separate inputs, and the root growth constant is derived as the sum of the two low packet ranks. The unit-group packet is bounded by the Leray multiplicity and the quadric Betti estimate; concatenating the signed packets gives the required pairwise expansion, with repeated eigenvalues permitted. The wrapper takes the paper's field hypothesis and the arithmetic base and mean identities. BinomialTail implements the numerical tail of Lemma 3 via a fixed tilt z=1/R; the result is at most 2(e x R)^t/(xR) for x>0, M<=Rt, xR<=1, t>=1, so decays if e x R<1. This is a distinct analytic proof of the tail bound, including M=0. Sources: Hexagon 2612.01398v1, pages 2–6, checked by rendered screenshots in this increment. Byte identity with the upstream PDF is still unconfirmed.

Explicit remaining geometric work: construct actual extension-field progression sums; construct cohomological traces and packets and prove their agreement with these sums; prove the boundary comparison via stratified localization and Artin vanishing; justify the twisted root weights; prove the unit-group local-system identification, the Leray power-map action and degeneration, and the Bezout smooth quadric presentation and Lemma 2. The TraceInterfaces module only checks consequences of these inputs, not their geometric validity. Lemma 3 still requires local-system comparison, mod-2 lifting, trace formula and inverse weight bounds. Proposition 2's derivative-fiber and resultant arithmetic is open. The new modules require their own CI result.

## Fifth increment: conditional Proposition 2

The 51-report baseline at 79d6c3e19ee07d72c26f27528a480c2d48212e9b passed. The new LongDivisor module follows pp. 4–6 of Hexagon 2612.01398v1 (rendered pages rechecked, upstream PDF byte identity unconfirmed). In particular the printed A excludes primes dividing Qh, and epsilon has exponent t. Both can be corrupted by PDF text extraction. The derivative fibers use t=ceil(d/p). The conductor bound M<=3n and d<=pt imply M<=600pt when n<200d. We choose c1=min(1/3200,epsilon/(200p)) as in the manuscript. The finite degree-bin count allows q^(d/2+nu+n/4800) times a constant, where nu=deg A; a polynomial factor 2n+1 is absorbed into another q^(n/4800). This leaves a total slack n/2400 in the main term, with an additive 1 absorbed in the constant q. The normalized fiber data and exact long expansion are explicit records. No final W-sum cancellation is assumed. The final bound includes at most 2n^2 blocks, with individual degree weights <=n^2 and pair counts <=q^(n-d).

Open: realize the fiber records via polynomial derivative kernels, monic representatives, Pellet/resultant formulas, local complete character sums, and actual etale cohomology; establish the degree-bin count from the squarefree-part congruence and uniform small-factor count. Prove the exact reindexing of longPart by expanding the second von Mangoldt weight. These are substantive inputs, not discharged by the conditional assembly. The new module needs its own CI result. No full proof of Proposition 2 or Theorem 1 is claimed.

## Sixth increment: concrete derivative fibers and local square congruence

The derivative kernel is the image of expand K p on the degree-bounded residue space of dimension ceil(d/p). Mathlib's expand_contract in characteristic p supplies surjectivity onto the kernel. The monic degree-d fibers translate that kernel, and the finite partition by derivative values then gives exactly q^(d-t) attainable derivatives, each with q^t monic polynomials. The dimension and ceiling inequalities used by LongFiberValid are independent proof targets. SquareCongruence supplies the local sign-class implication for P^(2b) dividing A(Y²-Y0²) when P² does not divide A: split the prime-power divisibility, then use the two factors Y-Y0 and Y+Y0. The construction avoids valuations at zero. These correspond to the displayed congruence and fiber count on p. 6 of Hexagon 2612.01398v1, rechecked by page screenshot on this increment. The CRT assembly of the local sign classes and global count of Y, the identification of actual derivative records, and the uniform small-factor bound still need proof. No complete degreeCount witness or LongExpansionInput is claimed. The two new modules are provisional until CI passes.

## Uniform small-factor count

SmallFactors proves the counting argument on p. 2 in a quantified form: for every eta>0 there is C depending only on K,eta, such that 2^omega(g) <= C q^(eta*n) for all nonzero g of degree <=2n. The proof separates degrees below a fixed L from the remaining distinct prime divisors, uses the existing total-degree bound, and chooses L after eta but before n and g. The product of two such factors has the same form by halving eta. This supplies the uniform subexponential part of the squarefree-part and sign-class counts on p. 6 once their CRT enumeration is proved. It does not prove that enumeration. See the CI run for the elaboration status of these new statements.

## Seventh increment: CRT uniqueness and fixed-A counts

The actual printed p. 6 of Hexagon 2612.01398v1 was inspected by page screenshot in this increment. The squarefree part A uses primes not dividing Qh; the normalized tail has exponent epsilon*t. For fixed A, the representation D1 = lambda*A*G*Y^2, with exceptional G a product of a subset of the prime divisors of Qh, leads to Q^2*r' + (Q*u' - Q'*u) = lambda*A*G*Y^2. CRTCounting formalizes the finite sign-code injection: a solution is encoded by its sign vector at the supplied prime powers of Q and its quotient by the monic Q. Equality of sign codes implies equality of residues modulo Q by pairwise coprimality. The quotient has degree <=floor(d/2), so the count is bounded by 2^omega(Q)*q^(floor(d/2)+1), allowing all endpoint degrees. Partitioning derivatives by scalar and exceptional subset gives the fixed-A bound q*2^omega(Qh)*2^omega(Q)*q^(floor(d/2)+1). This is an explicit finite consequence of the factorization representation; it does not assert existence of that representation for every actual derivative. The factorization of Q and the actual squarefree-part construction are still inputs. The q factors from including zero in the scalar label set and counting endpoint degrees are harmless constants. The degree-bin theorem and direct link to LongFiberValid remain to be checked. New proof scripts require successful CI.

## Degree-bin connection

DegreeBins attempts the second counting step using the exact monic count q^nu for the squarefree part A, the fixed-A bound, and the uniform estimate for two prime-divisor counts. It explicitly derives q^(d/2+nu+eta*n) times a uniform constant for every eta>0, including eta=1/4800. The packet transfer requires distinct actual derivatives, the correct degreeA label, and the derivative representation data. It also supplies the fiberCount field from the verified derivative image theorem when t=ceil(d/p). Existence and correct assignment of these representation records are still open. The new module is provisional until CI passes.

## Eighth increment: normalized factorization

Factorization.lean constructs a PrimePowerFactorization for every monic Q from the support and multiplicities of Mathlib normalizedFactors. For nonzero f, the parity support is split between primes in primeDivisors H and its complement, and the square root takes the integer half of every multiplicity. The canonical polynomial identity has the prefactor C(leadingCoeff f)*A*G, shown squarefree by the distinct-prime multiset and a unit scalar; its root degree is bounded using divisibility by the square. The canonical degree-bin theorem uses these constructions instead of externally supplied factorization and representation records. It still requires that D1=Q²r+V is nonzero with degree <=2 deg Q+d for the actual derivative set. Connecting the concrete parity support to the character-sum local means and establishing the reindexing are separate open tasks. New scripts require their own successful CI run. This increment works directly from the existing formal interface; it does not claim a fresh PDF inspection.

## Concrete derivative numerator and exceptional zero

The 89-report CRT and DegreeBins baseline has passed. DerivativeNumerator connects the canonical data to D1(r)=Q²r+Q u'-Q'u, for u of degree at most deg Q. It uses the actual attainable derivative set, proves the degree bound 2 deg Q+d, and partitions it by whether D1 is zero. At most one distinct derivative can give D1=0 when Q is nonzero. The regular derivative-bin estimate applies to the nonzero subset; the contribution from the possible zero numerator to a character sum still needs its own bound. These are conditional arithmetic statements about the explicit numerator from the earlier interface. The new Lean module needs its own build and axiom audit. The attempted retrieval of the public PDF failed in this increment; no fresh page comparison is claimed.

## Ninth increment: local means and zero Wronskian

The 112-report canonical factorization and derivative numerator baseline passed. The upstream PDF was retrieved in base64 through GitHub (126431 bytes, blob 4a61c812473e5639a8a7a91c7c482e97a6eceb21), and the Flate-compressed page-5 and page-6 content streams were decoded and inspected. The web PDF renderer was unavailable, so no new visual rendering is claimed. The zero-D case in the manuscript is stronger than a cardinality estimate: for f=a+B W of positive degree coprime to B, D=B f'-B'f=0 implies f'=0 and hence mobius(f)=0 over a finite perfect field. LocalMeans attempts this proof, plus affine reindexing of one-root quadratic sums, deletion of one extra point, the exact distinct-root two-character sum via Mathlib's Jacobi sum, and odd/even exponent reduction including zeros. It proves the product bound from the local normalized means at the canonical ordinary odd primes, and gives the weighted puncture budget M<3n from the three divisor supports. The local means are over arbitrary finite fields of odd characteristic, not just prime fields. The residue field construction, relation of the actual local factors and puncture classifications to D1,D2,h (including shared roots at h), resultant/Pellet identities, and the geometric comparison of fiber and complete-product traces remain to be established. New scripts require their own successful CI.

## Actual residue fields

The 127-report baseline passed. ResidueCharacters uses AdjoinRoot P and the monic polynomial power basis to construct the finite residue field, prove its cardinality and characteristic, and realize pth-root parameters. The local normalized mean handles missing factors, positive even powers, shared zeros and an optional shift puncture. At an odd first exponent with no shift puncture and distinct roots when both are odd, it gives q^(-deg P) on the actual residue field. The affine root distinctness follows from Qv-Bu=h when P divides none of Q,B,h. The module still needs its own CI. The full assignment of local factors from the Wronskian and Pellet/resultant identities and the geometric trace comparisons are open. Mathlib v4.19.0 does not have a standalone polynomial resultant module; a roots-product/resultant construction or a separately cited classical identity is needed.

## Concrete local product and puncture budget

The 139-report residue-field baseline passed. This increment attempts to derive the local complete mean directly from polynomial coefficients Q,B,u,v,h, the monic derivative representative r and numerator polynomials D1,D2. Multiplicities outside coefficient primes determine exponents; the actual residue root is the negative pth root of r+u/Q (or r+v/B). At primes dividing the coefficient the affine form is constant and coprimality ensures its nonvanishing. The shift puncture is the first root at primes dividing h (the geometric identification requires Q coprime to h). For ordinary odd primes of D1 outside Qh the exact local mean bound follows from these data, using Qv-Bu=h to separate roots when both exponents are odd. The product bound thus requires no separate numerical local-mean assumption. A puncture upper budget follows from the two divisor supports plus the shift. Coincident points may be counted twice in this upper bound. The resultant identity linking these local weights to the Möbius function, geometric trace realization and the relation of the actual conductor to this budget are still open. No new PDF inspection is claimed. New proof scripts require their own successful CI.

## Complete quotient average

CompleteProduct attempts the actual Chinese remainder theorem for the product of distinct monic irreducibles: identify the principal ideal of their product with the intersection using pairwise coprimality, then use Mathlib's quotientInfRingEquivPiQuotient. The equivalence sends a polynomial to its actual residue classes. The normalized sum of a product of arbitrary real local weights over this quotient is exactly the product of the individual normalized means, using finite dependent sums and cardinalities. This treats the empty set of primes as the quotient by 1. The full product arithmetic is thereby separated from the geometric comparison with the restricted low-degree fiber and its cohomological trace. This is provisional until CI confirms the module.
