# TGFQ-ASTRA-01 • Source and dependency ledger

**Verification scope.** The default Mathlib project is conditional. The separate [public-module replay](#public-module-replay) builds the actual external geometric proof and checks the four direct applications and the ordered-pair interpretation. In that replay the conclusions use only the stated field assumptions. The original progression exponent and an independent mathematical review remain open. This ledger records an internal source review.

The [pinned six-page manuscript](https://github.com/patrickdugan/TwinGoldFqt/blob/d79c7bdebccd50527531b6bcfb4bbc02a5ef1087/TwinGoldFqt.pdf) has SHA-256 `8e99933b5341608c118005f0a9f4b3bfb9abfd68be70320e2bec905c5ffee96c`. The project uses Lean 4.35.0 and [Mathlib 56a0058](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679). The [compiler repair](https://github.com/patrickdugan/TwinGoldFqt/commit/2dc4526470ce8b789691614a16158d498705c8ad) passed [all 466 original reports](https://github.com/patrickdugan/TwinGoldFqt/actions/runs/49212208151). It proves equality of the two filtered sets by membership, avoiding a rewrite through a dependent decision procedure.

## Toolchain history

[The first Lean draft](https://github.com/patrickdugan/TwinGoldFqt/commit/abb90ba7cdcdcde549d0a3c4e7421cc751915a08) selected Lean 4.19.0. The [last 4.19 baseline](https://github.com/patrickdugan/TwinGoldFqt/tree/0f4d81d684d8351d54a5d0e64aa07fde7e77fd72) passed [577 reports](https://github.com/patrickdugan/TwinGoldFqt/actions/runs/49240813971). The new pins match the external Chowla project so the two libraries can be elaborated by the same compiler. This choice has no mathematical significance.

The port expresses splitting in an extension as `(f.map (algebraMap K L)).Splits`. The root comparison uses `AdjoinRoot.liftAlgHom` with the canonical algebra map. Ordered products use the lemmas with explicit nonnegativity hypotheses. The infinite sum and product limits still use the unconditional filter of all finite subsets. Both derivative label bounds retain the same exponents and the reflected family still uses `-B`.

## What the statements assert

All local declaration names below are in `TwinGoldFqt`. The field is a finite field K with characteristic p, p an odd prime and q its cardinality. `FieldSizeHypothesis` uses the strict inequality q > (600 exp(1) p)². Constants and cutoffs in the conclusions are chosen before n and the shift or remainder.

| PDF | Lean correspondence | Boundary |
|---|---|---|
| p. 1, Theorem 1 | `weighted_statement_iff`, `TheoremOne`, `correlation`, `mainTerm` | All nonzero shifts of degree below n, with the same error constant. The exponent for the unweighted conclusion may be smaller. |
| pp. 1–2, (1)–(3) | `correlation_split`, `short_uniform_of_progression`, `eulerCoefficientInput_proved` | The zero-degree divisor carries weight zero. The Euler proof uses an absolutely summable majorant and a weaker exponential tail sufficient for the stated existence of c. |
| pp. 2–4, Proposition 1 and Lemma 2 | `proposition_one_from_geometric_inputs`, `meanIdentityInput_proved` | The pole and mean arguments are available. The two trace formulae and geometric bounds listed below remain inputs. |
| pp. 4–6, Proposition 2 | `proposition_two_conditional`, `actualLongInput_of_regular_traces` | Fixed degree pairs use k ≤ n/2, j > ⌊101n/200⌋ and d = j−k > n/200. The analytic tail uses t = ⌈d/p⌉ and M ≤ 3n. |
| pp. 5–6, Lemma 3 | `character_geometry_of_comparison`, `lemma_three_tail` | The remaining inequality is (6) in the range specified below. |
| p. 6, irreducible pairs | `twin_count_statement_iff`, `singularSeries_uniform_lower`, `twin_count_eventually_positive` | Proper powers are removed with the n⁻² normalization retained. Uniform positivity of the singular series is arithmetic. Eventual positivity requires the asymptotic. |
| p. 1, Goldbach remark | `goldbach_statement_iff`, `goldbach_count_eventually_positive` | The PDF gives no separate quantified Goldbach formula. The companion counts ordered monic irreducible pairs with sum 2Xⁿ+h, for every n > 0 and every h of degree below n including zero. |

`UniformPrimeWitnesses` in StatementAudit states existence without using any of the counting definitions. One threshold N precedes n and both targets. For twins the polynomials are f and f+h, both monic irreducibles of degree n. For Goldbach the input is any degree-n polynomial T with leading coefficient 2. The proof `witnesses_of_asymptotics` recovers h=T−(Xⁿ+Xⁿ) by checking every coefficient of index at least n, including the leading term. It uses the uniform positivity theorems and the exact partner identity. This covers h=0 on the reflected side. The field-size condition in the PDF is essential to this application. The existence result does not concern rational primes in the integers.

The singular factors at primes dividing the argument are 1/(1−1/|P|), and at other monic irreducibles they are 1−1/(|P|−1)². All other indices of the product contribute one. `singularSeries_convergent_pos` justifies the product for nonzero arguments. For Goldbach the argument is always the **full target** T. The diagonal can contribute when both partners are powers of one prime. `goldbach_coprime_error` bounds its weight by n². A substitution of a fixed shift for T−2f would lose uniformity and would give a different sum.

## Reflected arithmetic and signs

Take the base point `longBasePoint K (-B) Q T`. Then Qv+Bu=T. The first factor is u+QW and the second is v−BW. `goldbach_fiber_data` proves the monic degrees, the intercept coprimality and the coprimality at each W. The proof uses `goldbach_partner_monic` in place of the strict-degree shift lemma. The derivative label r is W₀′. The representative W₀ occurs inside the local translations.

* For the first factor `longD1 K T (-B) Q r` equals Qu′−Q′u+Q²r.
* For the upper branch the **monic** Wronskian is D₂=Bv′−B′v−B²r. The CRT formula uses coefficient −B, so `longD2 K n l T (-B) Q r` equals −D₂. The input to `fiber_mobius_shifted_product` in `reflected_mobius_product` is B, v, −W₀, −Z, D₂. Oddness gives (−Z)ᵖ=−Zᵖ. `reflected_multiplicity` preserves prime multiplicities. `reflected_shift` moves χ_P(−1) to the scalar with the actual local exponent, zero if P divides B. This sign can be negative.
* For l ≤ n/2 the second numerator is the sentinel 1. Its character exponents vanish and the scalar includes μ(Q), possibly zero. `goldbach_zero_weight` treats an identically vanishing Wronskian separately.
* `goldbach_fiber_pointwise` and `goldbach_fiber_normalized` use the proved Pellet identity. The scalar has modulus at most one by `goldbachFiberScalar_abs`. Both `longRestrictedCharacterMean` and `longCompleteCharacterMean` take arguments T, −B, Q, r. `long_character_weight_CRT` identifies the same function on the two domains. `long_complete_character_mean` factors the complete average, and `reflectedCompleteProduct_bound` bounds it by q to the negative degree of the ordinary odd part of D₁ away from QT.
* The two Wronskian degrees are bounded by k+j and (n−j)+(n−k) using actual monic factors. Their sum is at most 2n. `goldbach_conductor_le` uses `puncture_degree_budget` and deg T ≤ n directly. The strict shift lemma giving M < 3n would not apply. The estimate M ≤ 3n suffices because d > n/200. The bin proof `reflectedLabel_uniform` uses deg(QT) ≤ 2n and T ≠ 0. No estimate needs deg T < n. `goldbach_target_properties` supplies exactly the two target bounds used. Its leading coefficient is two.
* `goldbach_long_of_character_geometry` constructs `GoldbachLongInput K (longSaving (fieldSize K) p)` conditionally. The hypothesis concerns only regular derivative fibers of eligible pairs. The exceptional fibers, weights, count of indices, conductor and degree bins have no geometric assumptions.

## Open inputs and exact scope of the reduction

`twin_and_goldbach_of_character_geometry` uses `ResidueTrace`, `RootTraceData` and `UnitTraceData` with `ResidueBaseIdentity`, `RootTraceFormula`, `RootLowWeights`, `BoundaryHighComparison`, `UnitTraceFormula`, `UnitCoefficientBound`, `LerayMultiplicity` and `QuadricBettiInput`. It also requires `RegularLongCharacterGeometryInput` and `GoldbachCharacterGeometryInput`. The trace families must work over every extension degree used by the pole argument. Standard axiom reports do not prove these hypotheses.

There is a second interface, `twin_and_goldbach_of_estimates`, with two outstanding estimates in addition to the same field assumptions.

1. `EventualProgressionEstimate` for some positive δ, nonnegative C and threshold d₀, all independent of modulus and residue. See the external ledger below.
2. `LongCharacterComparison` for both families. For 1 < t < deg(completeModulus) the required bound on the absolute difference of the two means is twice the sum of binom(M,i) q^(−i/2) over t−1 ≤ i ≤ M. Here M is the existing puncture budget. Coincident labels can be counted more than once in this upper bound. The complete modulus includes every prime of both numerator supports and the target, even if its local function is constant.

`residue_quotient_average` proves equality by translation averaging for t at least the modulus degree, including the modulus 1. For t ≤ 1 both means have modulus at most one and the matching condition is empty. For t > 1, `comparison_arrays` places the midpoint in degree zero and distributes half the difference with opposite signs in proportion to the binomial tail. When the tail is zero the difference must vanish. This proves that a numerical proof of (6) suffices for the record. It constructs no sheaf and supplies no cancellation in the remaining range.

The [deletion argument](ARRANGEMENT_COMPARISON.md) gives a paper-level proof of (6) for these puncture sets using standard étale results. The step from that argument to Lean remains open.

### Arithmetic deletion in `GateDeletion.lean`

For a function F let μₛ(F) be its mean over polynomials of degree below s, including zero. `AffineComparison K M F` requires |F|≤1 and the bound (6) for the difference of μₜ and μᵦ after every substitution Z↦A+BZ, for t>0 and b≥M. The affine uniformity is an explicit additional requirement of this sufficient condition. The previous fixed-family comparison remains available.

* `slice_mean` parametrizes the class Z≡a mod P by a+PY when e=deg P≤t, with exact mass q⁻ᵉ. For t<e, `slice_small` bounds its mass by q⁻ᵗ using uniqueness. The second box always has room for the whole slice because b≥M+e.
* `affine_slice_difference` controls the difference of the two removed means. For t>e the smaller comparison has dimension t−e and budget M. For t≤e the two absolute bounds suffice. With x=q⁻¹ᐟ² the cost is at most 2 x^min(t,e) times the tail with budget M and dimension t−e truncated at zero. `tail_block` applies Pascal’s identity to pay this cost and retain the old tail. `affine_delete` handles a zero multiplier modulo P separately. The forbidden value then removes either every point or none.
* `restores_power`, `restores_pair` and `restores_local` treat positive even multiplicity as an excluded residue, merge equal roots before parity reduction, and restore the target gate. The zero exponent contributes one everywhere. `restores_long` applies this procedure to the actual fiber, for either sign of B, with the original budget M. `long_complete_box` identifies the large-box mean with the CRT mean by taking b at least the complete modulus degree.
* `longOddPart` records the remaining translated sign product and the sum r of the degrees of its odd roots after merging. `period_longOddPart` proves boundedness and a period of degree at most r. `affine_of_interior` reduces its comparison to μₛ versus μᵣ for 1<s<r. In particular, `long_difference_small_odd` proves (6) **without a cancellation input** when r≤2, with arbitrary even factors and gates. This is a subcase of the long estimate.
* For r≥3 the original odd-product hypothesis still requires the interior inequality for every A and B. Two distinct odd translates at one residue prime can survive. The deletion argument above removes no such pair. The single primitive norm theorem does not apply directly. This fixed-fiber approach remains conditional. The averaged argument below avoids this comparison.

### Distinct residue primes after affine substitution

In `OddSupport.lean`, write s(V) for `longOddSupportDegree` at slope V. A prime P contributes deg P once if the merged odd product at P is nonempty and P does not divide V. Two different translates at P can both carry odd signs. Their product still depends only on the class modulo P by `oddPair_congr`. If P divides V then U+Vz has constant class. `period_active` and `period_longOddSupport` give a period of degree at most s(V) for the substituted product.

* `long_odd_means_eq` proves exact equality of the two means for s(V) ≤ w ≤ b. The variables w and b are box dimensions, distinct from the original derivative fiber dimension t.
* `long_difference_small_support` proves the original comparison (6) with all even factors and gates when s(1) ≤ 2. This includes two odd roots at one quadratic prime, where r=4. The regression in `gate_check.py` uses distinct translates 0 and X modulo X²+1 over F₃ with a separate forbidden class modulo X+1.
* `OddSupportComparison` retains only dimensions 1 < w < r with w < s(V). It preserves the original binomial tail with budget r even when s(V) is smaller. `odd_comparison_of_support` recovers the earlier input, and `twin_and_goldbach_of_external_and_support` leaves only this restricted comparison and the progression saving. This still includes configurations with parallel hyperplanes.

### Averaged alternative for the long sums

[The auxiliary-prime argument](AVERAGED_PRIMITIVE.md) changes the derivative partition and bypasses the old fiberwise comparison. The checked reduction now runs from the fresh prime and both exceptional-set counts through `long_inputs_of_averaged` to the original uniform conclusions. The default project stops at `AveragedRegularInput`. The bridge proves it from the primitive estimate using the finite expansion. See sections 6–8 of the linked ledger.

## External ledger

The following paths are relative to [ChowlaDraft at 88fe48fb](https://github.com/AxiomMath/LeanEval-solutions/tree/88fe48fb09ede5083add0877f1b2247f68c7a5dd/stacks/LeanEval/Chowla/ChowlaDraft). That tree [pins Lean 4.35.0](https://github.com/AxiomMath/LeanEval-solutions/blob/88fe48fb09ede5083add0877f1b2247f68c7a5dd/stacks/lean-toolchain). The table records source inspection. The optional progression replay described below imports four entry modules. It excludes the étale development.

| File and result | Matching check |
|---|---|
| `ShortInterval/IntervalCohomology.lean`, `finrank_intervalCohomology_le` | Monic squarefree E, a single interval norm, compact-support degrees t and t+1. The conclusion concerns that sheaf. |
| `Etale/MainEstimate/Transport.lean`, `map_intervalNormPoly_eq_fibrePoly` | Uses separability of the mapped E and nodup roots. There is one evaluation per geometric root. |
| `Etale/LocalModel/MonicConcentration.lean`, `monicOdd_genPos`, `monicEven_genPos` | The Vandermonde argument needs distinct evaluation points. Parallel hyperplanes over one evaluation point do not become independent by changing labels. |
| `Etale/Arrangement/GenPosConcentration.lean`, `exists_sq_mul_kummerUnitU`, `Hc_iso_H` | Check odd monodromy and general position before applying the concentration result. An even positive power retains a deleted zero with trivial quadratic character away from it. A gate can also delete a point with no odd character there. |
| `DerivativeExceptionalOverlap.lean`, `derivative_overlap_bound` | Requires nonzero derivative cross numerators. Rational distinctness alone does not imply this in characteristic p. For example with B=Q=1, u=0, v=T=2Xᵖ, the two offsets have equal derivative. This is an eligible upper branch at n=j=l=p, k=0, h=0. |
| `UniformRationalAffineBound.lean`, `exists_uniform_rational_affine_power_saving_of_card_gt_of_primitive` | Requires monic offsets and multipliers and a degree gap for each form. The reduced u can be zero or nonmonic. The reflected multiplier is −B and deg v = n−k = d+deg B. The explicit target gate would also need transport. |
| `Main.lean`, `theorem_1_1`, and `PrimitiveTwin.lean`, `weighted_twin_asymptotic_of_primitive` | A shift is quantified outside a Big-O predicate. This permits a shift-dependent constant or starting index. Neither suffices for shifts varying with n. |

For instance χ(x)χ(x−1) over F₅ has two zeros. A single primitive quadratic character on that residue field composed with a nonconstant affine map has one. Merging coincident punctures requires adding the exponents and preserving the union of excluded points. This obstruction concerns direct substitution only. It does not refute Lemma 3.

### Progression alternative

`PrimeProgressionBound.lean`, lines 523–537, `exists_primeProgression_power_saving_of_primitive` has the correct uniform order of quantifiers. Its two named inputs are `PrimitiveQuadraticShortBound` and `CorrectedReciprocalMobiusBound`. The external source offers `ShortInterval/Statement.lean`'s `primitiveQuadraticShortBound` with constant 2(√q+1), and `PrimitiveTwin.lean` uses `polynomialCorrectedReciprocalMobiusBound` with q ≥ 128. The manuscript threshold implies q ≥ 128.

Set m=deg M, d=n−m and ω=1/50. The condition (1−ω)m ≤ d follows from m ≤ ⌊101n/200⌋ since 99·101 ≤ 50·200. Also 0 < ω < 1/32 and 1+50/(1−32ω)=1259/9 < 600. Thus q > (600ep)² implies the required strict threshold. These comparisons are `progression_external_range` and `progression_external_threshold`.

`PrimeProgressionDivisorSplit.lean` defines the external sum over monic g of degree d at a+gM. `progression_external_representative` reduces arbitrary a modulo M. `short_of_eventual_progression` applies `progression_reindex`, bounds the omitted d < d₀ by q^(3d₀), and takes ε=min(δ,1/4). This yields the saving needed for assembly. The external conclusion does not specify the manuscript's exact δ. The arithmetic conversions below now hold in the pinned project. The optional bridge connects this interface to the external progression theorem under its primitive character hypothesis.

### Arithmetic transport

The new route is `twin_and_goldbach_of_external_and_odd` in `ComparisonRoute.lean`. Besides the same field hypotheses, it assumes `ExternalProgressionSaving K (1/50)` and `OddCharacterComparison K p hfield.1`. It derives the earlier two estimates without changing the uniform conclusions. Its short hypothesis is a transcription of the **conclusion** at the chosen ω. The following source matches use the same external revision as the table above.

| External declaration | Local definition and proof in `ProgressionRange.lean` |
|---|---|
| `MobiusDegreeSum.lean:20`, `MonicDegree` | `ExternalMonicDegree` has the same two predicates. `external_progression_sum_eq` constructs an equivalence from the local finset, reindexes the infinite sum and reduces it to a finite sum. |
| `VonMangoldt.lean:21`, `vonMangoldt` | `externalMangoldt` uses the singleton support of normalized factors. `external_mangoldt_eq` casts the natural value to the local real weight for monic f only. The degree inequality on a makes a+gM monic even when a=0. Equality for arbitrary scalar multiples would be false. |
| `PolynomialTotient.lean:25`, `polynomialTotient` | `externalTotient` counts units of the quotient by M. `residue_unit_iff` and `external_totient_eq` prove a bijection with reduced coprime representatives for every monic M, including 1. |
| `PrimeProgressionDivisorSplit.lean:194`, `primeProgressionVonMangoldtSum` | `externalProgressionSum` evaluates exactly a+gM. The external sum is over degree d, while a+gM has degree d+deg M. |
| `PrimeProgressionBound.lean:523–537` | `eventual_progression_of_external` converts the norm to absolute value and Nat.card to Fintype.card. All three witnesses δ, C and d₀ remain independent of d, M and a. |

The [external project](https://github.com/AxiomMath/LeanEval-solutions/blob/88fe48fb09ede5083add0877f1b2247f68c7a5dd/stacks/lakefile.toml) uses Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` and Stacks `c496df0d9beea9deaeabcea8492605f9a0a2313b`. A source import traversal (run `python3 lean-audit/progression_imports.py PATH_TO_CHOWLA`) from `PrimeProgressionBound`, `ReciprocalCancellation` and `ShortInterval.Statement` reaches 491 distinct LeanEval.Chowla modules and 276 distinct StacksFrontier imports at their boundary. This is a source inventory. It does not measure the transitive axiom dependencies of a proof or certify that the external library compiles under the local pins.

### Optional LeanEval bridge

The default build uses only Mathlib. `lean-audit/ExternalBridge.lean` imports `PrimeProgressionBound`, `ReciprocalCancellation`, `ShortInterval.NormCharacter` and `ShortInterval.NormPolynomial` from LeanEval-solutions 88fe48fb. Together they have 280 Chowla source files in their import closure. The only boundary library is Mathlib. The check uses the same Lean and Mathlib pins as the default build. The source hashes in `chowla35.sha256` are relative to `stacks/LeanEval/Chowla` at that revision.

1. `reciprocal_threshold` deduces 128 ≤ q from the strict manuscript threshold. The bridge applies `ReciprocalCancellation.lean:20`, `polynomialCorrectedReciprocalMobiusBound`, so no reciprocal estimate is supplied by the caller.
2. `external_progression_of_primitive` invokes `exists_primeProgression_power_saving_of_primitive` at ω = 1/50. Its output elaborates directly as `ExternalProgressionSaving K (1/50)` by definitional equality. It requires A ≥ 1 and `ChowlaAndTwinPrimeOverFqT.PrimitiveQuadraticShortBound K A` as defined in `QuadraticPrimitiveBoundAdapter.lean:27`. This input is uniform in the modulus, character, translate and box dimension. It remains an assumption. The separate theorem `ShortInterval/Statement.lean:44` would supply it with A = 2(√q+1) but requires the geometric dependencies.
3. `twin_and_goldbach_of_primitive_and_support` combines this proof with `OddSupportComparison` and the original field assumptions, leaving the uniform conclusions unchanged. The progression saving is existential. This route does not prove the exact exponent stated in Proposition 1.

For the additional 29 axiom reports run `bash lean-audit/replay_bridge.sh PATH_TO_CHOWLA` from the checkout. The script stages the listed Lean sources in a temporary directory, checks their hashes before compilation, builds the external imports and applies the same strict parser to the bridge. These 29 reports are separate from the default CI inventory.

### Primitive character reduction

The following matches use [the same pinned short-interval sources](https://github.com/AxiomMath/LeanEval-solutions/tree/88fe48fb09ede5083add0877f1b2247f68c7a5dd/stacks/LeanEval/Chowla/ChowlaDraft/ShortInterval).

* `primitive_norm_box` uses the actual primitive equality from NormCharacter, the coefficient-vector equivalence and `eval_intervalNormPoly` from NormPolynomial. The interval sum is integer-valued before taking the norm.
* `interval_betti_cost` sums the two possible weights in cohomological degrees t and t+1. It retains the external factor 2, the binomial (m−1 choose t) and q^(t/2).
* `primitive_of_interval_betti` proves the full-interval case by nonprincipal character orthogonality. The triangle inequality handles every box where qᵗ is at most the envelope. Only the remaining boxes require `IntervalBettiInput`, the numerical conclusion of `Betti.lean:98` restricted to that range. The direct application below supplies this from the external étale proof.
* `progression_of_interval_betti` supplies the uniform short estimate. `twin_and_goldbach_of_betti_and_averaged` requires the field conditions, `IntervalBettiInput K` and `AveragedRegularInput K p`. It leaves no implicit geometric instance.
* `split_expansion_proved` supplies `SplitExpansionInput K p` in the default project. The [finite proof](AVERAGED_PRIMITIVE.md#8-finite-expansion-proof) covers all the original signed classes. The bridge theorems `twin_and_goldbach_of_primitive` and `twin_and_goldbach_of_interval_betti` each use just one additional estimate beyond the field hypotheses.
* `interval_reduce` replaces a by b=(a mod E)−((a mod E) mod Xᵗ). The resulting b has degree < deg E and is divisible by Xᵗ. This is a permutation of the box after reduction modulo E. `interval_zero_odd` uses a nonsquare constant c when b=0 and m=deg E is odd. Dilation by c permutes the box, and the Jacobi factor of c is (−1)ᵐ. The sum therefore vanishes. `interval_betti_of_reduced` restores the original Betti input and `twin_and_goldbach_of_reduced_betti` needs only `ReducedIntervalBettiInput` in addition to the field hypotheses.

### Geometric integration

The direct integration target is [BettiBridge.lean](BettiBridge.lean). It applies [exists_betti_bound](https://github.com/AxiomMath/LeanEval-solutions/blob/88fe48fb09ede5083add0877f1b2247f68c7a5dd/stacks/LeanEval/Chowla/ChowlaDraft/ShortInterval/Betti.lean#L98) using t<m to supply 0<m and t≤m. It uses the same shift, norm polynomial, two cohomological degrees and real normalization. The unchanged-header import hit a Linux mapping limit at `LocalModel.MonicDatum`. The public-module replay below offers a separate path through the same proof bodies. The full proof uses the quadratic cover, the degree-one point identification, the trace and weight bound, and `finrank_intervalCohomology_le`. Neither an import inventory nor a signature check verifies those dependencies.

Use the [Chowla directory](https://github.com/AxiomMath/LeanEval-solutions/tree/88fe48fb09ede5083add0877f1b2247f68c7a5dd/stacks/LeanEval/Chowla) and the [Stacks root](https://github.com/AxiomMath/Stacks/tree/c496df0d9beea9deaeabcea8492605f9a0a2313b). From the project root after `lake build`, run the following commands for the direct proof.

```bash
export LEAN_NUM_THREADS=2
python3 -B lean-audit/restore_stacks.py PATH_TO_CHOWLA PATH_TO_STACKS
python3 -B lean-audit/replay_betti.py PATH_TO_CHOWLA --full PATH_TO_STACKS --compact
```

* The optional first step is for a fresh Stacks checkout on x86-64 Linux with curl and the pinned Lean tools on PATH. It follows [AxiomMath’s cache format](https://stacks-cache.axiommath.workers.dev/lake/lake-cache-get-fast.sh) and [LeanEval’s public service](https://github.com/leanprover/lean-eval/blob/main/scripts/fetch_dependency_caches.py). The source closure covers 294 Chowla, 446 StacksCore and 20,489 StacksFrontier files. The helper checks SHA-256 of the source inventory and both published indices, then checks the Lake hash of every compressed artifact with `Lake.computeBinFileHash`. It stages the outputs separately and only installs the completed set. It consumes about 14 GiB for the Stacks build in addition to Lean, Mathlib and the source trees. This path trusts the publisher’s compiled Stacks modules, like using a Mathlib cache. To build Stacks from source instead, skip the first step and use a clean checkout with substantially more space.
* The second step stages the exact union of the Betti and bridge sources. Lake checks the dependencies and builds the missing modules. The flag `--compact` discards the generated Chowla setup files after successful module builds. To resume after interruption add `--reuse PRIOR_STAGE` with the directory printed by the previous run. Only compiled dependencies are shared. Both bridge files are recompiled as distinct modules. The strict parser checks 29 reports for ExternalBridge and four for BettiBridge.
* The direct targets are `interval_betti_from_chowla`, `short_and_long_from_chowla`, `twin_and_goldbach_from_chowla` and `prime_witnesses_from_chowla`. The short saving is existential. Both long bounds use one positive saving. The original Proposition 1 exponent and an independent mathematical review remain open.

The smaller checks can also be run separately. Signature mode extracts the type of the source theorem and passes it as a hypothesis. Its 33 reports include 29 repeated reports and four **conditional** applications. Preflight checks whether the external dependencies are available without compiling them. It can return a cache miss on a fresh project.

```bash
bash lean-audit/replay_bridge.sh PATH_TO_CHOWLA
python3 -B lean-audit/replay_betti.py PATH_TO_CHOWLA --signature STAGING_PATH_FROM_REPLAY_BRIDGE
python3 -B lean-audit/replay_betti.py PATH_TO_CHOWLA --preflight PATH_TO_STACKS --reuse PRIOR_STAGE
```

Run `lean --run lean-audit/PrimitiveImports.lean PATH_TO_CHOWLA PATH_TO_STACKS | cut -d. -f1 | sort | uniq -c` with the two source pins above. The Lean header parser follows 302 LeanEval, 446 StacksCore and 20,489 StacksFrontier modules from ShortInterval.Statement alone. This excludes Mathlib and Lean. The count is an import inventory, separate from the 280 compiled files for the optional bridge.

### Public-module replay

The original external tree mixes Lean modules and files with legacy imports. Legacy imports can require more than 65,530 simultaneous memory mappings. On the audit machine the loader reported an allocation failure while opening `InvertibleTrivialization.Basic.olean` for `LocalModel.MonicDatum`. The original source files and their default builds are preserved. The alternative uses the stock toolchain with public imports in an isolated project.

After the optional Stacks cache restore above, run

```bash
python3 -B lean-audit/replay_public.py PATH_TO_CHOWLA PATH_TO_STACKS --kernel
```

The script checks the source pins, stages 489 Chowla files and 76 companion files and records both SHA-256 digests for each file in `sources.sha256`. It leaves existing Lean modules unchanged. For the other 106 Chowla files and 75 companion files, it adds `module`, changes each import to `public import` and inserts `@[expose] public section` immediately after the imports. Reversing these edits must recover the original bytes. This changes declaration visibility and which private declarations are available during elaboration. It leaves every mathematical statement and proof body byte-for-byte intact. The replay does not alter Stacks or Mathlib.

Lake compiles all 76 companion modules. The strict parser checks 670 axiom reports. These comprise 632 for the default 73 modules, 29 for ExternalBridge, four for BettiBridge and five for PairMeaning. The command saves its output in the printed staging directory. To resume, add `--reuse PRIOR_PUBLIC_STAGE`. With `--kernel`, [ReplayPublic.lean](ReplayPublic.lean) invokes Lean’s kernel replay on the full private declarations of Betti, ExternalBridge, BettiBridge and PairMeaning against their public imports. Each run requests its own artifact map from `lake setup-file`. Without that map Lean opens all private dependencies even at the exported import level, exceeding the mapping limit. The driver follows [LeanChecker.lean at the pinned release](https://github.com/leanprover/lean4/blob/v4.35.0/src/lean/LeanChecker.lean#L16-L40), with the import level matching the public compiler mode. It does not replay the entire imported library from an empty environment.

[PairMeaning.lean](PairMeaning.lean) checks an explicit reading of the two counts in the public project. The proof of `ordered_prime_count` projects ordered pairs to the first coordinate and proves that projection bijective. It uses prime elements, polynomial degree with deg(0) = −∞, and both monicity conditions. The equations in `difference_count` and `sum_count` are g−f=h and f+g=T. The latter includes all targets of degree n with leading coefficient 2. The lemma `target_tail` subtracts the leading term to recover the residue. The theorem `equation_counts_from_chowla` gives both uniform asymptotics directly for those sets. Each constant and exponent precedes the degree and the shift or target. These checks record our interpretation of the Goldbach remark. They do not constitute an independent review of that interpretation.

The published cache is a trust boundary. Rebuilding the complete Stacks closure from source, an independent check of the mathematical interpretation and the separate proof of the manuscript's geometric lemmas are outside this replay. The manuscript itself credits earlier work by Sawin and Shusterman on the polynomial twin-prime result and describes Goldbach in a remark. The companion’s Goldbach conclusion explicitly fixes two monic degree-n summands. It gives one count per ordered pair.

## Audit and replay

Run `bash lean-audit/reproduce.sh` in a clean clone with the pinned toolchain, Python 3 and Node available. An optional `lake exe cache get` can populate Mathlib's build cache first. The replay runs all nine arithmetic programs, checks the PDF and module inventory, runs `lake build`, re-elaborates every proof module and applies `check_axioms.py`. The only permitted dependencies are `propext`, `Classical.choice` and `Quot.sound`. The added reports include 19 original supporting theorems. The text inventory is a guard for the repository's declaration style. Lean computes the transitive axiom dependencies.

`gate_check.py` enumerates 1,555 slices, 252 affine maps, 996,750 local values and five mixed-degree examples of the two means. It also checks the auxiliary identity 972 times and enumerates 13,365 distinct probe images across three divisor tests. The direct reflected factorization program checks 151,116 weights across 331 targets. The extension of `fiber_specialization_check.js` compares 6,354 additional regular reflected point evaluations over F₃ and F₅ against direct factorization, including negative signs on 202 regular fibers. It checks 47 zero fibers, 600 complete quotients with 124,018 tuples, and 34 surjective mean equalities. These finite checks neither prove the uniform estimates nor substitute for independent review of the mathematical correspondence.

The manuscript, arithmetic definitions, dependency pins and earlier strict parser are unchanged. This ledger supersedes the candidate status in `GOLDBACH_LONG.md`. CI and bundle identities belong in the delivery record so the source does not refer to its own commit hash.
