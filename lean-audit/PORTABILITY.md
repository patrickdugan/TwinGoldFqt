# Historical migration plan

The [current source ledger](TGFQ-ASTRA-01.md) supersedes the 4.19 toolchain status below.

Inspected during the expanded December 14 continuation. Verified baseline: 6aaad6598fc6bc74f037ca83f10247c478d2b393, CI 49172970692, 279 axiom reports. Earlier repair 3e450fdb12f3a857f3f9bd79c1cac10daff1955a passed 267 reports in CI 49172702791. Subsequent failures in 49173242999 and 49173376072 are recorded below. The current proof is a conditional audit, not an unconditional formalization.

## New external source inspection

AxiomMath/LeanEval-solutions commit 88fe48fb09ede5083add0877f1b2247f68c7a5dd contains a substantial Chowla development under stacks/LeanEval/Chowla:
https://github.com/AxiomMath/LeanEval-solutions/tree/88fe48fb09ede5083add0877f1b2247f68c7a5dd/stacks/LeanEval/Chowla

Its own checked-in stacks/lakefile.toml and lake-manifest.json specify Lean 4.35.0, mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679 and AxiomMath/Stacks c496df0d9beea9deaeabcea8492605f9a0a2313b. These are a candidate compatible set; do not substitute the floating heads of Stacks or Weil. The existing TwinGoldFqt development uses 4.19.0 and has not been ported. No external proof has been independently compiled or axiom-audited in this iteration.

Source map (all paths relative to the pinned ChowlaDraft directory):
- Pellet.lean: pellet_formula, including repeated factors and the unit case; depends on DiscriminantSign, DiscriminantZero, FrobeniusFactorOrbits, PermutationSignOrbits and QuadraticFrobenius.
- NormResultant.lean: norm_mk_eq_resultant; DerivativeResultant.lean: pellet_affine_derivative_numerator. Compare with the local monic resultant laws and signed Wronskian identity before replacing assumptions.
- PolynomialTotient.lean and TotientEulerFactors.lean: finite arithmetic identities. RegularizedEulerIdentity.lean, SingularCoefficientDecay.lean and SingularCoefficientAbel.lean: candidate analytic inputs. The uniform constants must be rechecked with shifts of degree < n.
- Etale/Arrangement/GenPosConcentration.lean and Etale/MainEstimate/: candidate geometric input to restricted/complete trace comparison. Verify the actual affine section, degree and conductor parameters and trace conventions; a matching theorem name is insufficient.
- Main.lean and ../Solution.lean: theorem_1_1 has q > 685090 p^2 and exists epsilon > 0, forall h != 0, a Big-O assertion as X tends to infinity. The Big-O constant may depend on h. It therefore does not directly discharge the uniform-in-h bound in this companion, even under a stronger field-size threshold.

The new availability of this source revises the earlier claim of a missing geometry library: a concrete port and statement-transport route exists. It is not an instantiated dependency. Preserve the verified 4.19 branch and make an independently built migration candidate before replacing the pinned toolchain.

## Semantic boundary

The derivative label r is W0', whereas the local affine intercept is W0 itself. FiberRealization.actualCompleteProduct uses longRepresentative, as required. Regression: over F3 take W0=T^2+1, r=2T, P=T and s=0. The quadratic character of W0 mod P is 1 while that of r mod P is 0. Complete means may be translation invariant; this does not license substituting r in a pointwise restricted-trace identity.

GoldbachTransport proves the exact involutive monic partner count and a proper-prime-power error for injective monic-preserving partner maps. The slope-minus-one correlation requires its own analytic proof: the fixed-shift difference for T-f is T-2f, which varies with f in odd characteristic. No Goldbach asymptotic is inferred from the fixed-shift theorem. The target convention here is leading coefficient two with arbitrary lower coefficients. The precise manuscript Goldbach formulation still needs fresh page comparison.

## Reproducibility and failures

The old LongReindex final sum needed explicit product notation and a fully specified summand. Both repairs passed at 3e450fd. FiberRealization failed at the definitional equality of canonical labels and at the zero normalized fiber goal. EulerArithmetic failed at the implicit id product rewrite. This increment makes those rewrites explicit where still present. Recovery sorryAx reports in failed runs are excluded, not accepted axioms.

The independent JS replay adds exact rational finite Euler coefficients, cumulative coefficients, totient enumeration, Goldbach proper-power conversion, and the representative counterexample. F3: 30 coefficient and 30 cumulative checks, 40 totients, 120 targets, 7380 pairs, 93 nontrivial proper-power errors. F5: 25/25, 156, 155, 16275, 150. F7: 20/20, 400, 56, 2450, 49. All passed in the JS isolate. Run node lean-audit/resultant_check.js. New Lean declarations and any repairs require full CI.

The remaining acceptance blockers are full green CI on the head, exact Pellet/resultant descent or a checked port, actual geometric trace instantiation, uniform coefficient summability and derivative evaluation at one, source-matched Goldbach analytic transport, and independent final semantic/dependency review. No fresh PDF rendering or standalone Git bundle is claimed. Keep the upstream PR draft and withhold author notification.
