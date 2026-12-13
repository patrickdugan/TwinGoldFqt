# Tail audit and submission gate

Source is the six-page PDF in upstream git blob 4a61c812473e5639a8a7a91c7c482e97a6eceb21. The original manuscript is unchanged. This iteration decoded the exact pinned PDF content streams for pages 1–4; the preceding iteration inspected pages 5–6. The public PDF render endpoints were unavailable during this turn. Earlier rendered-page checks are recorded in README.md. This is a conditional proof companion and remains a draft. Do not describe the original theorem as formally verified.

## Verified frontier and pending integration

- d367c5c6febc2526633a62bc5d3f42463a22672f: run 49138996442 passed (182 reports).
- d0fe82dd4e3baa5b2afa5dcef9441cc6d7fd0482: run 49139093718 passed (191 reports, standard Lean axioms only).
- 2d601fcd5f380b0e762a391a33a65694c8d3f1b1: run 49140251005 failed in ShortTail; the compiler built all of ResultantNormalization, DivisorAssembly, MeanTail and PrimePairs, with 37 additional clean axiom reports. Four of five ShortTail declarations printed clean dependencies. These are partial build results, not an all-green job.
- 120221a820a0eda3c5cd20c76c1b7e3f74b003f6: run 49140504800 repaired the initial ShortTail failures but still failed at rewriting the top-level lambda in the uniform estimate.
- a2de768fb1c491f44c5ab4e53503484ab46d2f47: repaired that rewrite, includes EulerTail and LongReindex. Full current CI and axiom audit are required before any updated verification count.

Use the most recent successful run, rather than the number of scheduled reports, for external claims.

## Page/dependency ledger

| Location | Source-faithful arithmetic or analytic step | Verified or pending dependency |
|---|---|---|
| 1, equation (1) | Squarefree divisor subset cancellation gives the exact Mobius-log identity; nonzero joint prime-power weights imply coprimality to h. | ArithmeticTail, full green at 182. |
| 1, equation (1) and split | Reindex by actual monic C,B of complementary degrees, with both coprime to h. | DivisorAssembly clean in partial build; correlation_divisor_sum and correlation_split. |
| 1–2, short range | C of degree j and coprime to h parametrizes the progression exactly. Removing B not coprime to h costs at most deg h in Lambda mass. | ArithmeticTail; MeanTail clean, dropped_weight_bound clean in partial build. ShortTail final assembly needs full green. |
| 2, Euler series | Euler coefficients are sums of mu(C)/phi(C) over actual coprime monics. EulerCoefficientInput explicitly exposes derivative identity and weighted absolute convergence/norm. | EulerTail attempts to prove uniform saving 1/16 from those coefficient facts; construction of the facts remains open in Lean. See independent derivation below. |
| 2–3, Proposition 1 | Mean of Lambda over all monics equals q^n; omitting nonunits subtracts the actual prime-power weight. Exact progression mean follows by unique remainder. | MeanTail clean in partial build, meanIdentityInput_proved. |
| 2–3, Proposition 1 | Pole support, grouped exponential traces, uniform rate with delta = log_q(sqrt(q)/(600ep))/2. | Pole, Progression, PropositionOne and TraceInterfaces passed. Actual root-cover/unit-group geometry remains input (base extension traces, boundary invariance, low weights, Leray/Betti). |
| 4, Lemmas 1–2 | Pascal recurrence and binomial sum, scalar-commutation consequence. | Bounds passed. Kummer generation, localization, smooth generic section, specialization, inertia, and actual spectral sequence construction are absent. |
| 4–5, Proposition 2 | C=u+QW and Z=v+BW, Qv-Bu=h, k<j, deg W=j-k, fixed coprime B,Q. | LongReindex attempts Bezout base solution, uniqueness, degree and exact congruence sum. Full second Lambda expansion, case split and all-block witness still need proof. |
| 5, Pellet/resultants | Root products, resultant sign swap, Wronskian identity, Frobenius Vandermonde cast identity. | PelletResultant fully green (191). Root enumeration, descent to K, Frobenius permutation cycle count, discriminant identification, and repeated-root Pellet branch remain to be connected. |
| 5, fixed derivative | Actual affine character normalization over quotient residue fields; nonmonic resultant factors tracked separately. | ResultantNormalization clean in partial build. Named classical resultant laws and Pellet identity remain explicit hypotheses. |
| 5–6, Lemma 3 and derivative fibers | Finite field quotient construction, local means, puncture upper budget, CRT complete average, kernel and exact fiber count, actual canonical squarefree factorization, CRT fixed-A count. | Modules through CompleteProduct passed (162). Relating restricted fiber average to complete product requires real geometric comparison; mod-two lifting and Frobenius weights still missing. |
| 6, Proposition 2 | Explicit normalized trace tail, degree-bin estimate, exponent savings and n^4 assembly from valid LongBlock records. | LongDivisor passed, conditional on LongExpansionInput. No actual family of LongBlock records is constructed for longPart. |
| 6, conclusion | Proper-power count and uniform weighted-to-unweighted error; Goldbach monic partner and involution. | PrimePairs clean in partial build. Goldbach needs the slope -1 correlation variant and its separate arithmetic/geometric transport. Fixed-shift twin result alone does not imply it. |
| Integrated conclusion | Explicit common c and proof calls for mean, split, short error, absorption and prime powers. | EulerTail.prime_pairs_from_geometric_and_euler is proposed; depends on all trace inputs, LongExpansionInput, and EulerCoefficientInput. No claim of unconditional completion. |

## Independent mathematical Euler derivation (not yet a Lean proof)

For q above the manuscript threshold and h nonzero, put Q_P=q^deg(P), m=deg(P), R=sqrt(q). Squarefree divisor factorization and the CRT unit count give phi(C)=prod_{P|C}(Q_P-1). Thus the formal Euler coefficients a_j are exactly eulerCoeff h j, and
A_h(z)=prod_{P not dividing h}(1-z^m/(Q_P-1))=(1-z)H_h(z).
The last equality uses the zeta series for monic polynomials, sum q^j (z/q)^j=1/(1-z), and unique factorization. In the weighted absolute coefficient algebra at radius R, the regular factor of H is
(1-z^m/(Q_P-1))/(1-z^m/Q_P)
=1-z^m/[Q_P(Q_P-1)] * sum_{ell>=0}(z^m/Q_P)^ell.
Its distance to 1 in that norm is R^m/[Q_P(Q_P-1)(1-(R/q)^m)] <= C_q q^(-3m/2). At most q^m primes have degree m, so the sum of the distances over all primes is bounded by C_q sum_{m>=1} q^(-m/2). The factor of H for P|h is 1/(1-z^m/Q_P), of norm <=2 because q>=4. Consequently the product converges in the coefficient algebra and ||H_h||_R <= C_q 2^omega(h). This follows from completeness and submultiplicativity; partial product differences are bounded by a uniform product norm times exp(sum of remaining distances)-1. The exceptional set is finite. By the already formalized SmallFactors estimate, for any eta>0 this bound is <=C_{q,eta} q^(eta n), uniformly for deg h<n. Multiplication by 1-z costs a factor 1+R. Since sup_j j q^(-j/4) is finite, sum_j j|a_j|q^(j/4) <= C_{q,eta} q^(eta n). Take eta=1/32.

At z=1, each regular H factor equals 1-1/(Q_P-1)^2 and each exceptional H factor equals 1/(1-1/Q_P). The regular positive product converges to a positive value (summable deviations and factors bounded away from zero). The singular series is therefore the actual convergent product, with a positive uniform lower bound. Differentiation of A_h=(1-z)H_h at 1 gives sum j a_j=-H_h(1)=-S(h). The absolute coefficient norm just proved justifies differentiating there. The uniform derivative tail with k=floor(101n/200)+1 is bounded by C q^(n/32-k/4); multiplying by q^n gives at most C q^(15n/16), since k>=n/2. This is the numerical tail in EulerTail.

Lean still needs the actual totient/CRT unit equivalence, the finite coefficient identity, convergence in the weighted coefficient algebra and derivative/product evaluation. The mathematical argument above cannot be counted as the proof of EulerCoefficientInput inside Lean.

## Semantic findings and next gate

* q is a fixed cardinality, p is odd prime, CharP K p must be supplied; all constants are quantified before n and h. q>(600 e p)^2 is retained. Proper-power count uses n>0 from admissibility. The cutoff is exactly floor(101n/200). For Q=1 the residue u=0 is allowed; use deg zero = -infinity for this case rather than claiming natDegree(0)<0.
* Nonmonic resultant reduction requires leading-coefficient factors. Independent resultant_check.js checks a concrete counterexample to naively reducing the second argument modulo a nonmonic first one. The actual monic-family Wronskian normalization and zero-Wronskian case are separately exposed.
* Geometric verification is the main substantive library blocker. The pinned Mathlib has no ready-made formal theory of the étale cohomology, Grothendieck-Lefschetz trace, Deligne weights and specialization results used here. A finite spectral packet can model their consequences but cannot supply the missing theorems. The geometric hypotheses must be tied to the actual schemes and coefficient systems with exact references and individually audited statements; this is not achieved by accepting LongExpansionInput as a certificate.
* Reproduce using the pinned Lake manifest and workflow. Check clean source tree, all modules compiled, all printed dependencies allowlisted, independent small-field and resultant replays. No use of a successful arithmetic test as proof of an asymptotic or of geometry.
* Author notification and marking ready remain blocked. Required: full CI green for the final revision, constructive long-block indexing and geometry audit, Euler construction, Pellet descent/cycles, Goldbach variant, final statement/dependency review. No external notification or merge is authorized by this report.

## December 13 UTC: long-divisor arithmetic increment

Live baseline ae7f03e53876023f03706435b739bafc55829117, CI 49140963529: success, all 243 axiom reports passed, independent arithmetic enumeration passed. The pinned PDF blob was decoded again; pp. 4–5 explicitly split the second divisor L at deg L <= n/2, setting Q=L in the first branch and Z=L in the second. The equality boundary belongs only to the first branch. Q=1 gives u=0. The new LongReindex declarations in f83a308ee09d48c346af151fb595ab6a842e1fe7 and 3e31b47182cd829f1306a7c924b0e3d480df60b9 prove the proposed coprimality implication, fixed monic factor sum, complementary-divisor sum, weighted affine (C,Z) reindex, degree range, and second Mangoldt expansion. They are submitted for CI; they are not yet counted as verified. The second expansion retains the original divisor degree l, with k=l or k=n-l. This still needs the outer sum exchange and construction of actual derivative-fiber packets; it does not discharge LongExpansionInput.

Independent finite replay (same JS function appended to resultant_check.js; executed in a JS isolate before commit):

```json
[
  {
    "p": 3,
    "second": 2004,
    "blocks": 227,
    "pairs": 2048,
    "constantQ": 42,
    "tie": 115,
    "upper": 112
  },
  {
    "p": 5,
    "second": 3710,
    "blocks": 141,
    "pairs": 1944,
    "constantQ": 32,
    "tie": 18,
    "upper": 123
  }
]
```

second counts original divisor degree terms; blocks counts eligible fixed (n,h,j,k,B,Q); pairs counts direct (C,Z) solutions surviving C-coprimality; constantQ counts Q=1 blocks; tie counts 2k=n; upper counts 2k<n, where the complementary high-degree branch exists. Both weights mu(C) and mu(C)mu(Z) are compared pointwise on the exact pair sets. This is a finite independent test, not evidence of the geometric comparison. Run node lean-audit/resultant_check.js to replay. The existing workflow already runs that file. Current environment has no Lean executable and cannot resolve github.com via shell; the connector writes and CI are the reproducibility route. Full current CI remains required, with separate eventual geometric and Euler proof obligations. No author notification or ready transition.

## Outer arithmetic and derivative partition increment

Parent 7a99145950047952ca3453b7daf8d3ecc4bcd6de: CI 49142002685 was in progress at inspection; the independent arithmetic step succeeded. The last full verified baseline remains ae7f03e53876023f03706435b739bafc55829117 (243 reports). The new statements are pending Lean CI.

Added long_factor_exchange (C,B,Q exchange, eliminating Q not coprime to h or B), long_coprime_affine_sum (actual C-coprimality as a W indicator), derivative_weighted_partition and derivative_normalized_partition (actual derivative fibers and exact normalization by q^t). These are finite identities for arbitrary weights and introduce no analytic assumptions. The second-divisor degree l and its two Möbius cases must still be assembled in Lean into the full divisorTerm and LongBlock family. Actual trace data and normalized comparisons remain outstanding.

Independent JS replay for complete divisorTerm at fixed j, with l split and derivative bins: [{"p":3,"terms":88,"blocks":264,"fibers":932,"zero":356,"midpoint":92},{"p":5,"terms":48,"blocks":238,"fibers":750,"zero":172,"midpoint":18}].
Here terms counts (n,h,j,l), blocks counts eligible (n,h,j,l,B,Q), fibers counts actual derivative values per block, zero counts fibers of weight sum zero (not necessarily zero Wronskian), midpoint counts blocks with 2*l=n. The replay checks direct divisor weights versus affine derivative sums and the signed j*l prefactors, q^t fiber sizes and q^(d-t) derivative counts. Run node lean-audit/resultant_check.js. No Lean executable or network Git clone is available in the working container; GitHub Actions is required to verify the new proof scripts. This does not discharge LongExpansionInput or change draft readiness.

## Outer degree assembly and block budgets

Parent 191ce8b7ada27ab5bfae1a06b7c78508b945b5c9: CI 49148228854 completed successfully, including all 253 printed axiom reports and the independent arithmetic replay. CI 49142002685 for 7a991459 also completed successfully. The live TAIL_PLAN was read and AGENTS.md was absent at repository root and both touched directories. This increment proposes nine additional audited Lean declarations: the compact second Mangoldt expansion, actual signed divisorTerm expansion, total affine base point with proved specification on eligible pairs, bounded branch-specific affine weight, exact normalized longPart formula, and the smaller-degree/pair/index/coefficient bounds. The finite outer j,l sums retain all coefficients and the midpoint appears once. The formula is for actual polynomial weights, not an existential LongExpansionInput. It does not yet supply trace arrays or construct LongBlockValid records.

Independent replay of the extended resultant_check.js executed in a JavaScript isolate before commit, including original tests: {"resultant":[{"p":3,"pell":120,"regular":1077,"zero":3,"constant":33,"degreeDrop":240},{"p":5,"pell":155,"regular":3875,"zero":0,"constant":25,"degreeDrop":0},{"p":7,"pell":56,"regular":2744,"zero":0,"constant":49,"degreeDrop":0}],"long":[{"p":3,"second":2004,"blocks":227,"pairs":2048,"constantQ":42,"tie":115,"upper":112},{"p":5,"second":3710,"blocks":141,"pairs":1944,"constantQ":32,"tie":18,"upper":123}],"outer":[{"p":3,"terms":88,"blocks":264,"fibers":932,"zero":356,"midpoint":92,"longParts":14,"pairCaps":88,"weightCaps":3228},{"p":5,"terms":48,"blocks":238,"fibers":750,"zero":172,"midpoint":18,"longParts":10,"pairCaps":48,"weightCaps":3750}]}. The outer replay additionally compares full longPart for each tested n,h, checks all eligible pair caps and all affine weight bounds, and checks the outer index cap 2*n^2. Run node lean-audit/resultant_check.js. These tests are finite checks; all new Lean proof scripts require fresh CI. No local Lean executable is available and shell Git fails DNS for github.com; the remote tree and CI are the reproducibility route. The acceptance gate remains open: construct indexed trace packets for the exact normalized sums, discharge the geometric and Euler inputs to their natural cited scopes, complete Pellet and Goldbach transport, independently review the statement and axiom ledger. No author notification or ready transition.

## Repair of the outer arithmetic CI

Run 49154755063 on f6e876c61de6cf0605f00586b017a153d2827b22 completed with failure. Independent finite arithmetic enumeration passed. Lean 4.19.0 reported three errors in LongReindex.lean: line 430 (nested conditional multiplication left after commutative normalization), lines 550 and 564 (card_product rewrites against the sprod notation rather than explicit Finset.product). The four affected reports contain sorryAx due to elaboration failure; they are excluded from the verified total. This repair distributes the remaining scalar factors across the conditional and explicitly rewrites product_eq_sprod before the two cardinality rewrites. No statement or mathematical hypothesis has changed. The previous fully verified baseline remains 191ce8b7 (253 declarations) until the repaired run passes. Root and touched-directory AGENTS.md were absent. Replay via the existing pinned CI and node lean-audit/resultant_check.js; no new finite examples were added in this repair.

## Concrete finite packet assembly

Parent 41f13fc83d4a5907e28d40a3025c6b640a6dc3a5: CI 49160882909 completed successfully, including all 262 printed standard-axiom reports and the independent arithmetic step. Root and touched-directory AGENTS.md returned 404. Five new proof scripts construct the finite enumeration, flatten the actual eligible pair sum, build LongFiberPacket from actual derivative values, prove its dimension/cardinality and transfer its local data, and construct LongExpansionInput from ActualLongInput. ActualLongInput supplies trace arrays with an exact identity for each concrete normalized affine Mobius sum, local trace bounds and degree-bin distribution. It supplies neither a W-sum bound nor a global LongBlock expansion. The local data are still conditional mathematical inputs, especially the geometric comparison and degree distribution, which must be independently discharged. The outer arithmetic, block counts, weights and normalization are now explicit theorem calls in the proposed bridge. Existing integrated asymptotic still takes LongExpansionInput; replace that argument with the narrower input only after CI succeeds.

The independent JS replay now additionally builds packet and block values in reverse enumeration order using integer numerators and a common exact denominator, and checks the empty-block case when present. Run node lean-audit/resultant_check.js. Full fresh Lean CI is required; no local Lean executable or shell GitHub DNS resolution is available. No standalone git bundle generated. No author notification or ready transition. Next: repair any CI diagnostics, construct the actual degreeA/conductor and local mean data via the previously verified residue and squarefree modules; audit the geometric comparison at its source-faithful scope.


## December 14 expanded continuation: concrete geometry inputs, Euler, resultant and Goldbach

The live completion contract was read and root and touched-directory AGENTS.md were absent. The verified baseline is 6aaad6598fc6bc74f037ca83f10247c478d2b393 (CI 49172970692, 279 reports); the earlier 267-report repair also passed. The expanded branch contains TotientCRT, ConcreteLong, FiberRealization, EulerArithmetic, SingularConvergence, GoldbachTransport and NormResultant. See PORTABILITY.md for the independent pinned LeanEval/Chowla source inspection and its quantifier mismatch. Concurrent implementations of Goldbach conversion were consolidated into GoldbachTransport at e25da044; both finite regression sets were preserved. No toolchain migration was made.

CI 49173547809 failed in EulerArithmetic and FiberRealization, with the next candidate fixing those definitional equalities. CI 49173818856 compiled FiberRealization with eight clean printed dependencies but failed in the Goldbach count coercion and a surplus tactic in SingularConvergence. CI 49173991187 confirmed the Goldbach divisor-sum theorem with clean printed dependencies, but failed in the count coercion, diagonal decidability, inverse sign, norm-resultant factor transport, small-integer case split and exponent arithmetic. The current scripts address these errors in commits 53c0b9c, 1f40525, a1686ae and 8fa50f3. Successful partial reports do not count as a full successful job. The current candidate was 8fa50f3a5e05aa3815e702f815234d57e46bf300 at inspection; fresh full CI is required.

### Goldbach arithmetic and negative result

The actual target T=2X^n+h has degree n in odd characteristic. The partner T-f is monic of degree n. The exact noncoprime deletion from the twin argument is false for Goldbach: common prime-power support forces T-f=f, which can contribute nonzero weight. At most one such f exists because two is invertible. The new theorems goldbach_coprime_or_diagonal, goldbach_diagonal_card and goldbach_coprime_error establish the arithmetic reduction with an additive error at most n^2. goldbach_divisor_sum expands the coprime correlation exactly, and goldbach_progression_reindex identifies the reflected progression with residue T modulo C. The analytic long-divisor estimate for slope minus one, and its uniform constants for a target of degree n, still require proof. The Goldbach singular factors must use T itself, not just h. A fixed-shift twin theorem is insufficient.

Independent replay of 331 targets and 26,105 candidate ordered pairs over F3/F5/F7: the diagonal correction was nonzero for 44/65/35 targets respectively, with maximum deleted weight 16/9/4. The minimal example T=2X loses weight 1 if the diagonal is deleted. Twin versus Goldbach counts differed for 94/134/46 targets, including F3, n=2, h=1 (Goldbach 2, twin 0). The exact coprime divisor expansion passed for all 331 targets, 1,292 degree terms and 34,164 reflected progression sums, including 331 constant moduli. These independent checks were executed in a JavaScript isolate before commit; the pinned workflow also runs node lean-audit/resultant_check.js.

### Remaining obligations

The norm-resultant construction supplies monic multiplication/reduction/nonzero and repeated-root branch, conditional only on the remaining reciprocity/root-product and Pellet squarefree descent for the full identity. Actual normalized fiber degree and conductor bounds and complete means now have explicit arithmetic construction; regular geometric trace comparison and Proposition 1 geometric hypotheses remain. Cumulative Euler coefficients are actual finite multiplicative weights; positivity/convergence of the singular product is proposed, while weighted uniform coefficient summability and derivative evaluation remain. The external LeanEval/Chowla development is a candidate port, not an audited imported dependency, and its fixed-shift statement does not directly imply uniformity. No unconditional result or author-ready acceptance is asserted. No standalone git bundle or fresh PDF rendering is available. Keep the draft and withhold author notification.


## Uniform Euler proof construction

Verified starting revision 285f83ee691abc4e5a8b2ef5ca9023dc5ad7b5e1, CI 49174320649: full build, independent arithmetic, and all 323 axiom reports passed. The norm-resultant, singular convergence, Goldbach arithmetic, and concrete long-fiber bridge modules are included. The live completion contract was read; root and touched-directory AGENTS.md returned 404.

The new approach uses actual monic polynomials rather than assuming an infinite formal Euler product. For a monic f, let b_h(f) be the product of local values 1 at primes P|h and -1/(|P|-1) at the other prime divisors. The verified EulerArithmetic identity is q^j H_j = sum_{deg f=j} b_h(f), with H_j = sum_{i<=j} a_i. The proposed EulerMajorant proof encodes every finite monic set injectively by bounded vectors of prime multiplicities, so its absolute weighted mass at t<=1/2 is bounded by a finite product of local geometric sums. At a regular prime P of degree m the factor is at most 1+4(t/q)^m, and at an exceptional prime at most 2. The regular product is bounded by exp(4 sum_P monicDecay(t/q)(P)), finite by the already verified degree count and geometric convergence. The total bound is that constant times 2^omega(h), uniform in h.

Taking t=q^(-1/2) for q>=4 gives |H_j| <= C_q 2^omega(h) q^(-j/2). The identity a_(j+1)=H_(j+1)-H_j gives an absolutely summable derivative weighted by q^(j/4); the uniform prime-divisor bound at eta=1/32 supplies exactly the required coefficient norm, without dependence on the shift. EulerBoxes proposes the reverse construction (unique prime multiplicities of a product, exact signed box sums, absolute convergence over monics, local evaluation at one). EulerEvaluation uses cofinality of these finite boxes to identify the total monic sum with the actual convergent singular product. Grouping by degree and the exact Abel identity sum_{j<=N} j a_j = N H_N - sum_{j<N} H_j then yield the derivative sum -S(h). If the complete CI succeeds, eulerCoefficientInput_proved discharges all three former Euler assumptions, and prime_pairs_from_regular_geometric_traces takes only the remaining geometric hypotheses.

CI 49176198058 failed on finite dependent sums and the local geometric sum; CI 49176513532 exposed three remaining elaboration issues there; repairs in db882af3 allowed EulerMajorant to build in CI 49176761481. That job failed at the EulerDecay lexical delimiter and constant unfolding. CI 49176968582 compiled EulerDecay but failed on a prime replicate-membership case and the ambiguous singular-factor conditional in EulerBoxes. These sites have been repaired. Current full verification still requires fresh completed CI. Recovery sorryAx diagnostics are excluded from verified totals.

Independent exact rational Euler replay: four prime fields F3,F5,F7,F11, 64 finite exponent boxes with 20,800 polynomial vectors, 320 local majorant and singular-factor checks, 112 Abel identities. All passed in the JS isolate; the source is appended to resultant_check.js for CI replay. These are finite arithmetic checks only. They do not establish uniform convergence or any geometric input.

External source follow-up: the pinned LeanEval Chowla ShortInterval/Statement.lean contains quadraticShortCharacterSum_le and primitiveQuadraticShortBound with an extra factor 2 and a primitive squarefree quotient character, using étale geometry. Its exact statement is a short-interval sum bound of a single primitive quadratic character. A source-faithful transport must match the two-family punctured complete mean and the trace comparison in Lichtman's Lemma 3, rather than merely identifying a short-interval bound by name. GenPosConcentration.lean develops actual boundary-stalk vanishing for general-position arrangements. PrimitiveTwin.lean still places the fixed shift before Big-O, so its theorem alone cannot discharge our growing-shift uniformity. No 4.35 toolchain migration or external axiom audit was performed in this increment.

Remaining gate after successful Euler verification: actual geometric trace instantiation for Proposition 1 and regular derivative fibers, norm-resultant reciprocity and squarefree Pellet descent (or a checked source port), Goldbach's separate analytic transport. No author notification or ready transition.


## Euler evaluation compilation repair

Inspected complete failed run 49177441368 at 8a4b991ab84875979409997303dfbef3a871efaf. All ten EulerMajorant, thirteen EulerDecay and seven EulerBoxes printed reports have standard axioms only, and those modules built; the full job failed in EulerEvaluation. Repairs address dependent subtype rewriting, explicit attach-sum arguments, subtype projection type, Classical DecidableEq for monicBelowSet, explicit sup function, metric squeeze at zero, and the paperBase field-size inequality. No theorem statement is weakened. Full verification remains 323 until green CI. The prior independent enumeration step passed. AGENTS.md was absent in root and the two touched directories. No author notification or readiness transition. No local Lean or standalone bundle claimed.


## Verified Euler and resultant integration

Full CI at d08601120f3a84cc3f5ae5d533ac1899397aadd4 (49178065011) passed 365 standard-only reports, including 12 EulerEvaluation declarations and the removal of the explicit EulerCoefficientInput. The signed-box branch c36ea09928ad965b11542c95e18aae05748aa38d passed 377 reports in 49178140794; the quantitative tail and its independent rational replay are included. The independently built norm-root branch 14567315155ee77bf468085929f8708aab63f222 passed 337 reports in 49179338463, including 4 NormRootBridge and 10 NormRootProduct reports. In particular, normResultant_laws_proved establishes the classical resultant laws for the actual norm-product definition. This integration takes only modules from those green commits; a combined full audit is required before claiming 391 reports. The explicit Pellet proof is still a candidate at 2c0ae154640c835731570dd282b7b32cc6a041c9, on a separate branch; its latest repair normalizes the Frobenius generator equality. Local residue character transport is a separate candidate. The original manuscript and README are unchanged, and the upstream PR remains a draft. No author notification. No local Lean or standalone Git bundle. AGENTS.md absent.
