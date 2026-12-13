# Verification record

## Baseline passed

Commit: 97458c36c29f571ef225a7f0985cb0b97eacb538

GitHub Actions run: https://github.com/patrickdugan/TwinGoldFqt/actions/runs/49098725019

Lean 4.19.0, pinned mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b. The build succeeded, and separate invocations of Lean on each of Pole, Bounds and Arithmetic succeeded. The following unique axiom lines were extracted from the completed job log (timestamps and paths removed):

```text
'TwinGoldFqt.spectral_support' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwinGoldFqt.first_moment_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwinGoldFqt.hyperplane_betti_bound' does not depend on any axioms
'TwinGoldFqt.quadric_total_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwinGoldFqt.trace_tail_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwinGoldFqt.short_dimension_slack' depends on axioms: [propext, Quot.sound]
'TwinGoldFqt.long_dimension_slack' depends on axioms: [propext, Quot.sound]
'TwinGoldFqt.fiber_exponent_slack' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwinGoldFqt.commuting_scalars_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwinGoldFqt.theorem_one_of_inputs' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwinGoldFqt.weighted_pair_count_of_inputs' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The theorem hypotheses remain open mathematical inputs, even when the axiom report is clean.

## Expanded run (partial)

Commit: b0316f0a48e683536ee137b1e41cc3a0fcc98649

Run: https://github.com/patrickdugan/TwinGoldFqt/actions/runs/49099014826

Correspondence built and its six printed reports had standard Lean axioms only. Five Progression reports (unit_group_betti_bound, grouped_mass_le, grouped_expSum, two_trace_bound, progression_pair_bound) had standard axioms only. The module build failed at mean_from_pairwise: a final commutativity goal after field_simp. Absorption failed at denominator rewriting, explicit rpow rewriting, and a final commutativity goal. Failed declarations had Lean's error-recovery sorryAx. No failed declaration counts as verified.

The follow-up fixes these proof scripts. The status of the follow-up is determined by its own CI run, not this historical evidence.

## Expanded baseline passed

Commit: 007ab7cceab662c9f9f4967bd976e6518906bd0f

Run: https://github.com/patrickdugan/TwinGoldFqt/actions/runs/49099354213

Full build and separate module invocations succeeded. Strict allowlist output:

```text
Pole: 2 audited declarations, standard axioms only
Bounds: 7 audited declarations, standard axioms only
Arithmetic: 2 audited declarations, standard axioms only
Correspondence: 6 audited declarations, standard axioms only
Progression: 6 audited declarations, standard axioms only
Absorption: 3 audited declarations, standard axioms only
PASS: 26 axiom reports
```

The PropositionOne extension has its own CI run. Its interfaces are mathematical hypotheses, not global Lean axioms.

## Exact-rate first build (partial)

Commit 2db8565718aa6385b96e7c89949a92f385d338b8, run https://github.com/patrickdugan/TwinGoldFqt/actions/runs/49099802077. All five analytic statements (paper_base_large, paper_delta_properties, multiplicity_envelope, rate_identity, progression_rate) had clean standard axiom reports. Three elaboration errors in unit-residue nonemptiness, the real norm coercion and decidability in the final assembly affected four reports. Commit b23939c396833219c4e386bf8e8f1574189d49d5 repairs these three sites. This is not a passing build for the whole extension.

## Conditional Proposition 1 passed

Commit b23939c396833219c4e386bf8e8f1574189d49d5, run https://github.com/patrickdugan/TwinGoldFqt/actions/runs/49099928928. Full build and individual module checks succeeded, including proposition_one_of_inputs at the exact paper delta.

```text
Pole: 2 audited declarations, standard axioms only
Bounds: 7 audited declarations, standard axioms only
Arithmetic: 2 audited declarations, standard axioms only
Correspondence: 6 audited declarations, standard axioms only
Progression: 6 audited declarations, standard axioms only
Absorption: 3 audited declarations, standard axioms only
PropositionOne: 9 audited declarations, standard axioms only
PASS: 35 axiom reports
```

## Missing-weight extension (first attempt)

Commit 17656a97637c727e99bebae5db19989379d5172a, run https://github.com/patrickdugan/TwinGoldFqt/actions/runs/49100082048. The first build failed at the natDegree-of-product rewrite in distinct_divisor_degree_bound, leaving four reported declarations with recovery sorryAx. The primeDivisor_properties report was clean. The follow-up uses the fully specified degree-product equality. Consult its own CI before claiming the degree bound is verified.

## Missing-weight extension passed

Commit 8805039a2d43558498e7883ada8cca55930aecd7, run https://github.com/patrickdugan/TwinGoldFqt/actions/runs/49100244734. Full build and separate module checks succeeded, including proposition_one_conditional with the omitted-weight bound discharged.

```text
Pole: 2 audited declarations, standard axioms only
Bounds: 7 audited declarations, standard axioms only
Arithmetic: 2 audited declarations, standard axioms only
Correspondence: 6 audited declarations, standard axioms only
Progression: 6 audited declarations, standard axioms only
Absorption: 3 audited declarations, standard axioms only
PropositionOne: 9 audited declarations, standard axioms only
MissingWeight: 5 audited declarations, standard axioms only
PASS: 40 axiom reports
```

## Trace and binomial-tail extension (first attempt)

Commit c295c5fd80a17be0830d306300b660452fd5733c, run https://github.com/patrickdugan/TwinGoldFqt/actions/runs/49108719973. All previous modules built/replayed with clean reports. Five new trace-packet reports were clean; the structure definitions lacked explicit field instances and produced recovery sorryAx in dependent statements. BinomialTail used a lemma name absent from the pinned Mathlib. The follow-up supplies field instances and proves exponent antitonicity directly. A passing build for these repaired modules has yet to be confirmed.

## Trace interfaces and Lemma 3 tail passed

Commit 79d6c3e19ee07d72c26f27528a480c2d48212e9b, run https://github.com/patrickdugan/TwinGoldFqt/actions/runs/49108905623. Full build and separate module checks succeeded.

```text
Pole: 2 audited declarations, standard axioms only
Bounds: 7 audited declarations, standard axioms only
Arithmetic: 2 audited declarations, standard axioms only
Correspondence: 6 audited declarations, standard axioms only
Progression: 6 audited declarations, standard axioms only
Absorption: 3 audited declarations, standard axioms only
PropositionOne: 9 audited declarations, standard axioms only
MissingWeight: 5 audited declarations, standard axioms only
TraceInterfaces: 8 audited declarations, standard axioms only
BinomialTail: 3 audited declarations, standard axioms only
PASS: 51 axiom reports
```

## First Proposition 2 build (partial)

Commit eb3c460f69ea88bcfe1e92da97385b9d4ab7f00e, run https://github.com/patrickdugan/TwinGoldFqt/actions/runs/49124577804. Nine of eleven printed LongDivisor declarations had clean axiom reports; the last rewrite in long_fiber_uniform failed because qpow q 1 has a real exponent rather than a cast natural exponent. That theorem and proposition_two_conditional had error-recovery sorryAx. Commit c042017d81e9f94c9d9fab1586bd5b2b06ff07c7 replaces the rewrite with Real.rpow_one. The repaired revision requires its own successful CI.

## Conditional Proposition 2 passed

Commit c042017d81e9f94c9d9fab1586bd5b2b06ff07c7, run https://github.com/patrickdugan/TwinGoldFqt/actions/runs/49125639271. Full build and separate module checks succeeded at the exact stated longSaving, conditional on LongExpansionInput.

```text
Pole: 2 audited declarations, standard axioms only
Bounds: 7 audited declarations, standard axioms only
Arithmetic: 2 audited declarations, standard axioms only
Correspondence: 6 audited declarations, standard axioms only
Progression: 6 audited declarations, standard axioms only
Absorption: 3 audited declarations, standard axioms only
PropositionOne: 9 audited declarations, standard axioms only
MissingWeight: 5 audited declarations, standard axioms only
TraceInterfaces: 8 audited declarations, standard axioms only
BinomialTail: 3 audited declarations, standard axioms only
LongDivisor: 11 audited declarations, standard axioms only
PASS: 62 axiom reports
```

## Derivative and square congruence extension (partial)

Commit efc75dd96cdf5a793eb8edc61c5149c25f2f5af7, run https://github.com/patrickdugan/TwinGoldFqt/actions/runs/49126227333. DerivativeFibers and SquareCongruence both built: seven plus three standard-only axiom reports. SmallFactors failed at the explicit finset argument to filter_card_add_filter_neg_card_eq_card, with three recovery sorryAx reports. Its smallMonics_card_le report was clean. Commit 168e2512c282aa71e957826ef36f7d12f92bf397 fixes the implicit argument. The 62-report baseline remains fully verified.

## Complete 76-report arithmetic baseline

Commit 168e2512c282aa71e957826ef36f7d12f92bf397, run https://github.com/patrickdugan/TwinGoldFqt/actions/runs/49126933451. Full build and separate axiom rechecks passed.

```text
Pole: 2 audited declarations, standard axioms only
Bounds: 7 audited declarations, standard axioms only
Arithmetic: 2 audited declarations, standard axioms only
Correspondence: 6 audited declarations, standard axioms only
Progression: 6 audited declarations, standard axioms only
Absorption: 3 audited declarations, standard axioms only
PropositionOne: 9 audited declarations, standard axioms only
MissingWeight: 5 audited declarations, standard axioms only
TraceInterfaces: 8 audited declarations, standard axioms only
BinomialTail: 3 audited declarations, standard axioms only
LongDivisor: 11 audited declarations, standard axioms only
DerivativeFibers: 7 audited declarations, standard axioms only
SquareCongruence: 3 audited declarations, standard axioms only
SmallFactors: 4 audited declarations, standard axioms only
PASS: 76 axiom reports
```

## First CRT build (partial)

Commit dd5f2a052c2d54af6d3558e31e75371d85ec5aa8, run https://github.com/patrickdugan/TwinGoldFqt/actions/runs/49127084254. Two CRTCounting statements had clean axiom reports; six had recovery sorryAx. Errors involved dependent rewriting of Q and the cardinality of product finsets. The follow-up replaces dependent rewrites by equality calc blocks and uses the notation of the card_product theorem. These repairs and DegreeBins require a new successful build.

## Independent arithmetic enumeration

Local pure-Python run, using crt_check.py (Git blob 580fe0b6b2832cacfdc644eb195dfe6250c1e91c, SHA256 6cfee19eea21ece95f3f642ca1276fc8c3cefca38eecc8ab0e46728ccf24f6fc):

```text
sign congruences: 96 cases, 1968 nonempty classes, 9160 solutions; PASS
derivative and fixed-A counts: 96 cases, 2136 derivatives, 2129 nonzero D, 1843 part bins; PASS
```

This independent enumeration uses only prime fields of orders 3 and 5 and small polynomials, deliberately outside the large-q hypothesis. It checks the arithmetic identities, sign-code injection and finite bounds. It is not a replacement for the general proof or a verification of the analytic estimates.

## CRT replay and partial degree-bin build

Commit cfd788f31ac1790367c27b54cdbad80b7dc7f3e7, run https://github.com/patrickdugan/TwinGoldFqt/actions/runs/49127396354. The independent enumeration step passed on the runner; all eight CRTCounting declarations built with standard-only reports. Three of five DegreeBins reports were clean; the other two depended on error-recovery sorryAx because positivity did not unfold qpow. Commit d3109fa1ebbd849aad4a4390a380cdc0500041f9 supplies explicit nonnegativity. Actual runner lines:

```text
sign congruences: 96 cases, 1968 nonempty classes, 9160 solutions; PASS
derivative and fixed-A counts: 96 cases, 2136 derivatives, 2129 nonzero D, 1843 part bins; PASS
⚠ [6667/6670] Built TwinGoldFqt.CRTCounting
info: ././././TwinGoldFqt/DegreeBins.lean:166:0: 'TwinGoldFqt.degree_bin_card' depends on axioms: [propext, Classical.choice, Quot.sound]
info: ././././TwinGoldFqt/DegreeBins.lean:168:0: 'TwinGoldFqt.packet_fiber_count' depends on axioms: [propext, Classical.choice, Quot.sound]
info: ././././TwinGoldFqt/DegreeBins.lean:169:0: 'TwinGoldFqt.packet_degree_count_of_bin' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Complete CRT and degree-bin baseline

Commit d3109fa1ebbd849aad4a4390a380cdc0500041f9, run https://github.com/patrickdugan/TwinGoldFqt/actions/runs/49128845491. Full build, independent arithmetic replay, and all 89 axiom reports passed.

```text
sign congruences: 96 cases, 1968 nonempty classes, 9160 solutions; PASS
derivative and fixed-A counts: 96 cases, 2136 derivatives, 2129 nonzero D, 1843 part bins; PASS
Pole: 2 audited declarations, standard axioms only
Bounds: 7 audited declarations, standard axioms only
Arithmetic: 2 audited declarations, standard axioms only
Correspondence: 6 audited declarations, standard axioms only
Progression: 6 audited declarations, standard axioms only
Absorption: 3 audited declarations, standard axioms only
PropositionOne: 9 audited declarations, standard axioms only
MissingWeight: 5 audited declarations, standard axioms only
TraceInterfaces: 8 audited declarations, standard axioms only
BinomialTail: 3 audited declarations, standard axioms only
LongDivisor: 11 audited declarations, standard axioms only
DerivativeFibers: 7 audited declarations, standard axioms only
SquareCongruence: 3 audited declarations, standard axioms only
SmallFactors: 4 audited declarations, standard axioms only
CRTCounting: 8 audited declarations, standard axioms only
DegreeBins: 5 audited declarations, standard axioms only
PASS: 89 axiom reports
```

## First canonical factorization build

Commit 7c40f03647ba3fb20cb006e671557437bb38277b, run https://github.com/patrickdugan/TwinGoldFqt/actions/runs/49129133592. Eleven of fifteen Factorization reports were clean. The two elaboration failures were rewriting a lambda identity map as Multiset.map id, and an omega goal whose applied lambda was not beta-reduced. Four dependent reports contained error-recovery sorryAx. Commit 9f308d4310fd4938dfd29bcec81bd4c07a13905d repairs these failures; its successful build is not assumed here.

## Canonical factorization and derivative numerator passed

Commit abe09ff63f5cc4b7811d135420fd74feb320dc51, run https://github.com/patrickdugan/TwinGoldFqt/actions/runs/49129389159. Full build, independent replay and all 112 standard-axiom reports passed.

```text
sign congruences: 96 cases, 1968 nonempty classes, 9160 solutions; PASS
derivative and fixed-A counts: 96 cases, 2136 derivatives, 2129 nonzero D, 1843 part bins; PASS
Pole: 2 audited declarations, standard axioms only
Bounds: 7 audited declarations, standard axioms only
Arithmetic: 2 audited declarations, standard axioms only
Correspondence: 6 audited declarations, standard axioms only
Progression: 6 audited declarations, standard axioms only
Absorption: 3 audited declarations, standard axioms only
PropositionOne: 9 audited declarations, standard axioms only
MissingWeight: 5 audited declarations, standard axioms only
TraceInterfaces: 8 audited declarations, standard axioms only
BinomialTail: 3 audited declarations, standard axioms only
LongDivisor: 11 audited declarations, standard axioms only
DerivativeFibers: 7 audited declarations, standard axioms only
SquareCongruence: 3 audited declarations, standard axioms only
SmallFactors: 4 audited declarations, standard axioms only
CRTCounting: 8 audited declarations, standard axioms only
DegreeBins: 5 audited declarations, standard axioms only
Factorization: 15 audited declarations, standard axioms only
DerivativeNumerator: 8 audited declarations, standard axioms only
PASS: 112 axiom reports
```

## Independent local mean and Wronskian replay

Local Python replay of local_means_check.py (blob 5b618fbe4b22846bdcbf2df1de433e5e6ef1b591, SHA-256 14610a398a68ba84fd192551db2de52c3b32bb64f88585dc85c8b82214fb519b):

```text
F_3: 3 single sums, 60 exponent-pair sums, 72 powers; PASS
F_5: 5 single sums, 180 exponent-pair sums, 200 powers; PASS
F_7: 7 single sums, 364 exponent-pair sums, 392 powers; PASS
F_9: 9 single sums, 612 exponent-pair sums, 648 powers; PASS
F_25: 25 single sums, 4900 exponent-pair sums, 5000 powers; PASS
F_3: 1080 coprime Wronskians, 3 vanishing; PASS
F_5: 19500 coprime Wronskians, 0 vanishing; PASS
```

Quadratic extension fields use explicit nonsquare moduli, so the tests cover the residue-field identities beyond prime fields. The counts test the exact local character sum and parity identities and the zero-Wronskian implication. These are finite arithmetic tests, not a check of the large-field analytic hypothesis.

## First local means build

Commit 2bcc9f3239bc424f592ec3267294d2ffd3925035, run https://github.com/patrickdugan/TwinGoldFqt/actions/runs/49131189541. Twelve of fifteen LocalMeans reports had standard axioms only, including the single-root, punctured, two-root and normalized local means and the canonical product bound. The three others had recovery sorryAx due to the inferred zero degree type in omega and missing Decidable instances in the puncture statements. The divisorIndicator definition and an explicit natDegree=0 proof repair these sites. Consult the new CI for the repaired status.

## Complete local-mean baseline

Commit aa1048f928b8d201fda0f9b03ce9695ba0252404, run https://github.com/patrickdugan/TwinGoldFqt/actions/runs/49131456989. Full build, independent replay, and all 127 printed standard-axiom reports passed.

```text
sign congruences: 96 cases, 1968 nonempty classes, 9160 solutions; PASS
derivative and fixed-A counts: 96 cases, 2136 derivatives, 2129 nonzero D, 1843 part bins; PASS
F_3: 3 single sums, 60 exponent-pair sums, 72 powers; PASS
F_5: 5 single sums, 180 exponent-pair sums, 200 powers; PASS
F_7: 7 single sums, 364 exponent-pair sums, 392 powers; PASS
F_9: 9 single sums, 612 exponent-pair sums, 648 powers; PASS
F_25: 25 single sums, 4900 exponent-pair sums, 5000 powers; PASS
F_3: 1080 coprime Wronskians, 3 vanishing; PASS
F_5: 19500 coprime Wronskians, 0 vanishing; PASS
Pole: 2 audited declarations, standard axioms only
Bounds: 7 audited declarations, standard axioms only
Arithmetic: 2 audited declarations, standard axioms only
Correspondence: 6 audited declarations, standard axioms only
Progression: 6 audited declarations, standard axioms only
Absorption: 3 audited declarations, standard axioms only
PropositionOne: 9 audited declarations, standard axioms only
MissingWeight: 5 audited declarations, standard axioms only
TraceInterfaces: 8 audited declarations, standard axioms only
BinomialTail: 3 audited declarations, standard axioms only
LongDivisor: 11 audited declarations, standard axioms only
DerivativeFibers: 7 audited declarations, standard axioms only
SquareCongruence: 3 audited declarations, standard axioms only
SmallFactors: 4 audited declarations, standard axioms only
CRTCounting: 8 audited declarations, standard axioms only
DegreeBins: 5 audited declarations, standard axioms only
Factorization: 15 audited declarations, standard axioms only
DerivativeNumerator: 8 audited declarations, standard axioms only
LocalMeans: 15 audited declarations, standard axioms only
PASS: 127 axiom reports
```

## Residue field repair (run 49132393864)

The prior increment ed8fbd281243319ff46e30e98710e8fa8e71d02d failed to elaborate. Independent finite checks succeeded; the Lean errors were:

```text
error: ././././TwinGoldFqt/ResidueCharacters.lean:35:8: unknown identifier 'ringChar_of_prime_eq_zero'
error: ././././TwinGoldFqt/ResidueCharacters.lean:36:2: no goals to be solved
error: ././././TwinGoldFqt/ResidueCharacters.lean:147:28: unknown constant 'Option.none_ne_some'
error: ././././TwinGoldFqt/ResidueCharacters.lean:149:4: unsolved goals
error: ././././TwinGoldFqt/ResidueCharacters.lean:153:12: tactic 'rewrite' failed, did not find instance of the pattern in the target expression
error: ././././TwinGoldFqt/ResidueCharacters.lean:173:6: tactic 'rewrite' failed, did not find instance of the pattern in the target expression
```

Repair: qualify CharP.ringChar_of_prime_eq_zero, prove the none-case pointwise rather than invoke a nonexistent lemma, and change Real.rpow into the HPow notation before rewriting. This repair requires a new successful CI run.

## Actual residue-field baseline passed

Commit ad81b3ecab916ef11a383fe74ee04a16a0e37209, run https://github.com/patrickdugan/TwinGoldFqt/actions/runs/49135288513. Full build, independent replay, and all 139 printed standard-axiom reports passed.

```text
Pole: 2 audited declarations, standard axioms only
Bounds: 7 audited declarations, standard axioms only
Arithmetic: 2 audited declarations, standard axioms only
Correspondence: 6 audited declarations, standard axioms only
Progression: 6 audited declarations, standard axioms only
Absorption: 3 audited declarations, standard axioms only
PropositionOne: 9 audited declarations, standard axioms only
MissingWeight: 5 audited declarations, standard axioms only
TraceInterfaces: 8 audited declarations, standard axioms only
BinomialTail: 3 audited declarations, standard axioms only
LongDivisor: 11 audited declarations, standard axioms only
DerivativeFibers: 7 audited declarations, standard axioms only
SquareCongruence: 3 audited declarations, standard axioms only
SmallFactors: 4 audited declarations, standard axioms only
CRTCounting: 8 audited declarations, standard axioms only
DegreeBins: 5 audited declarations, standard axioms only
Factorization: 15 audited declarations, standard axioms only
DerivativeNumerator: 8 audited declarations, standard axioms only
LocalMeans: 15 audited declarations, standard axioms only
ResidueCharacters: 12 audited declarations, standard axioms only
PASS: 139 axiom reports
```

## Local polynomial factor baseline

Commit 29739a67e93861f419594a35a09e26f649c82b6b, run https://github.com/patrickdugan/TwinGoldFqt/actions/runs/49137025468: 154 axiom reports passed, full build and independent replay successful. Initial CompleteProduct run 49137316597 failed on finite dependent product enumeration; five CRT declarations had clean reports. Commit 04b7bf7f1aedc28b256bc3940bcbfdcf972440fe adds the missing DecidableEq parameter and explicit sum function. The subsequent arithmetic extension is provisional pending CI.

## Independent resultant normalization replay

Base: 228ea322a4b2dd4f1501190089778a54d244211c. The independent, dependency-free Sylvester determinant replay in resultant_check.js executed in a JavaScript isolate before publication. Over F_3, F_5, F_7 respectively: 120, 155, 56 Pellet checks; 1077, 3875, 2744 regular Wronskians; 3, 0, 0 zero Wronskians; 33, 25, 49 constant nonzero numerators; 240, 0, 0 derivative degree drops. The nonmonic counterexample in F_5 checks Res(2X+1,X)=4 versus Res(2X+1,2)=2. No unconditional reduction modulo a nonmonic first polynomial is used. These finite checks do not establish the classical identities in Lean or the geometric estimates.

ResultantNormalization.lean derives the fixed denominator and both resultant swap signs from separately stated classical resultant laws, and the pointwise Mobius character identity conditional on Pellet. It also attempts the assumption-free pointwise affine character normalization on actual residue fields, including zero and arbitrary multiplicity. Source references: Carmon–Rudnick (1.5), Bhargava–Ivanyos–Mittal–Saxena Definition 2.5 and Lemma 3.3, GKZ Chapter 12 product formula (1.3). The classical resultant descent and the Frobenius cycle-count/discriminant identification remain open; the Lean increment is provisional until its own CI passes. No fresh manuscript rendering was available.

## Tail integration tranche

Full successful runs: CompleteProduct 49138505365 (162), ArithmeticTail 49138996442 (182), PelletResultant 49139093718 (191). At 2d601fcd5f380b0e762a391a33a65694c8d3f1b1, run 49140251005 built ResultantNormalization (6), DivisorAssembly (9), MeanTail (12), and PrimePairs (10), with standard axioms only; the ShortTail failure prevented the final complete audit. Its first four declarations were clean. Run 49140504800 exposed one further top-level rewrite issue. Commit a2de768fb1c491f44c5ab4e53503484ab46d2f47 fixes that rewrite and contains the proposed Euler and long-affine extensions. See TAIL_REPORT.md for the dependency ledger, classical Euler calculation, and exact unresolved verification obligations. This is not a full proof.


## Fully verified 323-report baseline

Commit 285f83ee691abc4e5a8b2ef5ca9023dc5ad7b5e1, CI https://github.com/patrickdugan/TwinGoldFqt/actions/runs/49174320649: full successful build, separate module rechecks, independent arithmetic replay, PASS: 323 axiom reports. Includes TotientCRT (3), ConcreteLong (9), FiberRealization (8), EulerArithmetic (6), SingularConvergence (8), GoldbachTransport (10), NormResultant (12), as well as all previous modules. Mathematical hypotheses remain explicit. The Euler proof extension described in TAIL_REPORT.md requires its own full successful CI.


## Fully verified Euler and norm-resultant milestones

- d08601120f3a84cc3f5ae5d533ac1899397aadd4, CI 49178065011: PASS 365 standard-only axiom reports, full build and arithmetic replay.
- c36ea09928ad965b11542c95e18aae05748aa38d, CI 49178140794: PASS 377 standard-only axiom reports (includes 12 EulerValueBox declarations).
- 14567315155ee77bf468085929f8708aab63f222, CI 49179338463: PASS 337 standard-only axiom reports (includes 4 NormRootBridge and 10 NormRootProduct declarations, on the earlier 323-report base).

The merged candidate contains all of those source modules, with expected 391 reports; CI on the merged commit is required. These counts do not discharge the remaining explicit geometric hypotheses, Pellet descent, or Goldbach analytic transport.
