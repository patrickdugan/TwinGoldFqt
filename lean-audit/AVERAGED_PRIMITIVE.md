# An averaged route using only the primitive interval estimate

The arithmetic reduction for the long sums is proved in Lean. The optional bridge applies the primitive estimate to both sums. It changes the derivative partition and therefore does **not** prove the comparison for every original fiber. The goal here is a power saving uniform in all eligible parameters. Its deep input is the primitive quadratic short-interval estimate below. The last section records the source matches and the open formalization steps.

## 1. Separate the two families before taking derivatives

Fix the data of (5) on page 5. Write k=deg Q, d=j−k>n/200, deg B=n−j. In the reflected case B in this note denotes the signed coefficient −B₀ with B₀ monic. Thus
```
C = u + QW,    Z = v + BW,    Qv − Bu = T,    deg u < k,
```
with u=0 allowed, T nonzero of degree at most n and Q,B,T pairwise coprime. The two polynomials are monic of degrees j and n−k for monic W of degree d. We need a bound for the sum over W of μ(C) times the indicator (C,T)=1, with the additional factor μ(Z) in the paired case. The other branch has the constant factor μ(Q), of modulus at most one.

Take ρ=⌊d/100⌋ and a monic irreducible R of degree ρ coprime to QBT. We work for d sufficiently large depending only on q. Such an R exists since the total degree of irreducibles of degree ρ is q^ρ+O_q(ρ q^(ρ/2)), whereas deg(QBT)≤2n<400d. This count also follows by subtracting proper powers in the total von Mangoldt identity. Bounded d implies bounded n and can be absorbed uniformly into the final constant.

Write W=a+RY with deg a<ρ and Y monic of degree D=d−ρ. At most two a make either u+Qa or v+Ba zero modulo R. Their normalized contribution is at most 2q^(−ρ). For each other a let
```
A₁ = QR,    c₁ = u + Qa,    A₂ = BR,    c₂ = v + Ba.
```
Then (Aᵢ,cᵢ)=1. This follows modulo R by the exclusion and modulo Q and B from the relation for T. Also (A₁,T)=1. In the reflected case the second multiplier has leading coefficient −1, but the polynomial Z is still monic. For r=Y′ put Nᵢ=Aᵢ²r+Aᵢcᵢ′−Aᵢ′cᵢ. A vanishing Nᵢ for a factor actually used kills its Möbius weight by coprimality, positive degree and perfectness. Omit the second numerator and every overlap condition in the single case.

The key identity for the paired case is
```
A₁² N₂ − A₂² N₁ = R² ((QBR)T′ − (QBR)′T) = E.
```
E is independent of r and a, has degree O(n), and is nonzero. Indeed the parenthesis modulo R is −QB R′T, nonzero by separability and the choice of R. This handles even a p-th power T/(QB), for which working directly with the old derivatives can leave identical numerators. The construction uses no leading coefficient or strict smaller-degree assumption on T.

## 2. Two exceptional sets

Put t=⌈D/p⌉ and s=⌊t/100⌋. For large D we have s≥1 and 1+sp<D. Each attained derivative has q^t monic preimages by the derivative kernel calculation.

First consider primes outside A₁A₂ dividing both N₁ and N₂. Let L be their squarefree product. It divides E. For fixed L with deg L≥s the fraction of Y satisfying L∣N₁ is at most q^(−s). Indeed, for all such Y and deg z<s the map
```
(Y,z) ↦ Y + X z^p
```
is injective into the monic polynomials of degree D. Equality of two outputs gives L∣A₁²(zᵖ−wᵖ) after differentiation. Since (L,A₁)=1 and L is squarefree, L∣z−w. Hence z=w and then Y is determined. There are q^o(n) possible L, uniformly in E. For clarity, for any fixed cutoff h the number of distinct primes of degree at most h is bounded in terms of q,h and there are O(n/h) larger factors. Let h grow after taking the upper limit in n. This proves the asserted subexponential bound for squarefree divisors, also for all other polynomials of degree O(n) below. Thus deg L≥s costs at most q^(−s+o(n)).

Second let ν be the total degree of the odd prime factors of N₁ outside A₁T, counting each once. The number of derivatives with ν≤s is at most
```
(s+1) C_q q^(D/2 + n/4800 + s)
```
by `canonicalDegreeLabel_uniform` with coefficient A₁, offset c₁ and H=A₁T. Indeed deg c₁≤deg A₁, deg A₁≤n and deg H≤2n. The fraction of Y in these bins is at most this expression times q^(t−D). Its exponent apart from the polynomial factor is at most
```
−D/2 + n/4800 + 1.01(D/3 + 1) ≤ −0.1 d + O(1)
```
since p≥3, D≥0.99d and n<200d. These bounds are uniform in a and R.

## 3. The remaining fibers have a primitive sign

Fix a remaining derivative and write Y=Y₀+U^p with deg U<t. Apply the shifted Pellet identities of pages 5–6 to the new coefficients. For reflection use the monic multiplier B₀R and parameters −Y₀ and −U, absorbing the sign in a scalar of modulus at most one. At each prime the local factors are quadratic characters with a translated root, raised to the numerator multiplicity when the multiplier is invertible, together with a possible excluded residue from the target. A positive even power deletes a residue. A prime dividing its multiplier contributes no translated sign from that form.

Fix U modulo L in all possible ways, writing U=b+LV, with b reduced and deg V<t−deg L. This costs no factor in the normalized estimate since the classes have equal size. The local weights at primes of L are now constants. At every other prime at most one form contributes a positive exponent. There is at least one odd sign left, since ν>s>deg L. In the single case L=1. No separation at infinity or general-position hypothesis on the original roots is needed.

Away from L, expand the remaining exclusions by inclusion-exclusion. These are even-power zeros and target gates. There are q^o(n) terms by the same factor count applied to N₁N₂T (or N₁T). Each consistent term fixes at most one value per selected prime, hence fixes V modulo a squarefree G coprime to L. Inconsistent choices give zero. For deg G≥s its relative mass is at most q^(−s), by polynomial division or uniqueness if deg G exceeds the available dimension. For deg G<s write V=c+GJ with c reduced, leaving
```
w = t − deg L − deg G ≥ 0.98 t.
```
The odd signs outside L that supply ν occur at primes outside T. A simultaneous positive exponent of the other form there would put that prime in L. Thus none of those surviving signs is removed by any selected exclusion. After evaluating the constants at G, the remaining signs form a nonempty product indexed by distinct primes not dividing LG. The product of these primes, C₀, is squarefree and monic. Each affine function of J has invertible slope modulo its prime. Factor the slopes out of the quadratic characters and use CRT on the shifts. Up to a scalar of modulus at most one, the product is χ(J+z) for a **single primitive quadratic character** modulo C₀. Every local component is the nontrivial residue-field quadratic character, extended by zero. Consequently the character is nonprincipal and is primitive in the precise local sense used by the external theorem.

## 4. Saving and uniformity

Let m=deg C₀. We have m≤deg N₁+deg N₂≤2n+2ρ, using deg Nᵢ≤deg Aᵢ+deg(cᵢ+AᵢY) directly from the Wronskian. For a single factor the same bound applies. If w≥m the complete mean is zero by CRT. Otherwise use the external primitive estimate with constant 2(√q+1). After dividing by q^w the bound is
```
2(√q+1) binom(m−1,w) q^(−w/2) ≤ 2(√q+1) (e m/(w √q))^w.
```
Here m/w≤(400.02/(0.98·0.99))p<413p, so the base is less than 413/600 under the strict manuscript threshold. The factor 2(√q+1) depends only on the fixed field. Since w≥0.98·0.99d/p and d>n/200, the gain absorbs the q^o(n) inclusion-exclusion cost. The same holds for each exceptional contribution above. This gives O_q(q^(d−c n)) for some c=c(q)>0 for the original W sum. Summing over at most q^(n−d) eligible pairs and the polynomially many weighted blocks preserves a positive saving. The choice of R may depend on the target and coefficients. The constants and all sufficiently-large cutoffs do not.

## 5. Source and formalization boundary

* The manuscript uses (5) and (6) on page 5 and the derivative bins on page 6. This variant bypasses (6) by bounding a different average. The original theorem of comparison for a fixed fiber remains open.
* In `GateDeletion.lean`, `auxiliary_cross`, `auxiliary_cross_ne_zero`, `auxiliary_common_dvd`, `derivative_probe` and `derivative_divisor_count` address the algebra and injection in sections 1–2. The existing arithmetic bin estimate is `canonicalDegreeLabel_uniform` in `ConcreteLong.lean`. The new coefficient pair shares R. Do not apply an old eligible-pair theorem requiring coprime multipliers to that pair.
* At [LeanEval-solutions 88fe48fb](https://github.com/AxiomMath/LeanEval-solutions/tree/88fe48fb09ede5083add0877f1b2247f68c7a5dd/stacks/LeanEval/Chowla/ChowlaDraft), `ShortInterval/Statement.lean` gives `quadraticShortCharacterSum_le`. The additive box is `ShortCharacterSums.lean:25`, the local primitivity predicate is `PrimitiveQuadraticCharacter.lean:212`, and the quantitative interface is `QuadraticPrimitiveBoundAdapter.lean:27`. The field, modulus, character, shift, dimension and normalization above are chosen to match these declarations.
* The auxiliary splitting idea is related to `UniformRationalAffineBound.lean` and the overlap count to `DerivativeExceptionalOverlap.lean`. This argument does not invoke their conclusions. It proves separation and counts monic parameters directly, allowing the reflected slope, arbitrary offsets and the coprimality gate.

## 6. Checked reduction and its exact remaining inputs

The default theorem `twin_and_goldbach_of_averaged` takes the short progression saving and `AveragedRegularInput K p`. It does not assume the older `OddSupportComparison`. The latter remains an open alternative.

| Step | Lean proof and scope |
|---|---|
| Choice of R | `fresh_prime_exact` in AveragedSplit uses the total von Mangoldt mass and an upper bound for proper powers. At q ≥ 4096², every nonzero G of degree at most 80000ρ misses a monic irreducible of degree exactly ρ when ρ ≥ 2. For G=QBT this follows from n < 200d and ρ=⌊d/100⌋. |
| Residue classes | `monic_residue_split`, `two_bad_classes`, `split_coprime` and `split_estimate` reindex the original sum, prove the coefficient coprimalities and charge at most 2qᴰ to the excluded classes. |
| Common divisors | `overlap_union` in AveragedExceptions charges at most 2^ω(E) q^(D−s) monic parameters, with no factor qᵗ lost. The formal set is slightly larger than in section 2. It allows every monic squarefree L of degree ≥ s coprime to the first slope and dividing both numerators. This also works in the single-weight branch. |
| Small labels | `small_label_count` lifts the bins to the parameter set. It uses (s+1) ≤ qˢ, giving A q^(D/2+n/4800+2s+t), including the zero first numerator. |
| Numerical saving | `split_numerics`, `split_cross_degree`, `overlap_saving` and `regular_partition_bound` in AveragedBound prove the exponent comparisons and the partition estimate. For e=n/(100000p), 2e ≤ s+1 and deg E ≤ 2n. The factor bound 2^ω(E) ≤ L qᵉ therefore gives at most L q q^(D−e). |
| Restoration | `class_bound` and `averaged_pair_bound` absorb both losses and the two bad classes. For d < 200 the uniform trivial bound applies. When s=0 the overlap test includes L=1 and the bound with factor q still applies. |
| Assembly | `averaged_signed_pairs`, `signed_long_sum` and `long_inputs_of_averaged` in AveragedAssembly recover both long estimates with saving min(c,1/(100000p)). They use the original degree ranges, both signs and the same constant for every target. |

The good-box estimate asks for constants c>0 and C≥0 independent of all indices and both targets. The default project now proves its finite decomposition. The optional bridge proves the estimate from the primitive interval bound. The source of that bound and the remaining verification work are described in [the ledger](TGFQ-ASTRA-01.md#geometric-integration).

## 7. Primitive sums on both sides

The optional bridge proves the analytic step in section 4. The field assumptions are unchanged. The theorem `twin_and_goldbach_of_interval_betti` now needs only `IntervalBettiInput K` in addition to those field assumptions. The reduced version also removes redundant shifts and zero cosets of odd conductor degree.

For the finite statement proved by `split_expansion_proved`, put s=⌊t/100⌋. For each actual surviving sum X from section 6, exhibit a nonzero polynomial F of degree at most 4n, a number b≤s and a decomposition X=∑ᵢ xᵢ of length at most qᵇ (2^ω(F))³. Each term must satisfy one of the following.

* Its absolute value is at most q^(t−b−s). This permits inconsistent terms, zero scalars and deletions fixing at least s dimensions.
* It equals a real scalar of absolute value at most one times a sum over J in the companion's `residues K w`. Each summand is a product of `normLocalCharacter K P (v P + u P * J)` over a nonempty set of distinct monic irreducibles P. The shifts are unrestricted and every slope u P must be coprime to P. The product modulus must have degree m≤2n+2⌊d/100⌋ and the dimension must satisfy t−b−s≤w≤t−b.

Here b=deg L. The factor cubed allows a separate binary choice per prime for each of the two numerator supports and the target. For nonzero numerators take F=N₁N₂T, omitting the second numerator for a single weight. A zero weight can use the empty expansion. The proof constructs this witness, including the bound on small terms. No positivity or independence between summands is presumed.

* `signed_affine_CRT` factors out the slopes with a single sign z satisfying z²=1. It uses the proved `normLocalCharacter_eq`, pinned `AdjoinRoot.norm_mk_eq_resultant`, `jacobiSymbol_mul` and `jacobiSymbol_eq_of_dvd_sub`. The companion CRT supplies the shift. `jacobi_modulus_nonprincipal` constructs a residue with value −1 at one prime and 1 at every other prime. `character_sum_residues` identifies the finite sum with the external sum over degreeLT, and `primitive_piece_of_local_signs` applies `quotientJacobi_squarefree_primitive` from PrimitiveQuadraticCharacter.lean. This step needs neither a geometric estimate nor a restriction on the degree of the shift.
* `primitive_box_width` proves m≤413pw, 0<w and n≤207pw with integer rounding. `primitive_scale` uses `long_decay_identity` with the full 600p allowance. `primitive_box_bound` uses the pinned `binomial_character_bound` from BinomialCharacterBound.lean in the interior and `quadraticShortCharacterSum_eq_zero_of_natDegree_le` from CompleteCharacterSums.lean when w≥m.
* With ε=`longEps q p` and e=min(1/(100000p), ε/(414p)), `primitive_piece_saving` bounds each term by A q^(1+t−b−2en) for any primitive constant A≥1. `primitive_expansion_saving` applies `two_pow_prime_count_uniform` with parameter e/6 and size 2n. Cubing costs at most a fixed constant times q^(en), so the total is at most C q^(t−en). The constants precede every choice of target, modulus and residue.
* `averaged_of_primitive_expansion` supplies `AveragedRegularInput`. In `twin_and_goldbach_of_primitive_expansion`, the same primitive bound drives the progression and the long sums. `primitive_of_interval_betti` supplies that bound from the restricted Betti input in the final version.

## 8. Finite expansion proof

All six modules below belong to the Mathlib-only project. `split_expansion_proved` works over any finite field of odd prime characteristic. The numerical field threshold is used later for the estimates.

1. In ExpansionAssembly, `signed_monic_data` separates the two degree arguments. Only the ordinary branch uses deg T < n. Reflection uses `goldbach_affine_degrees` at the full target, including h=0. `split_expansion_proved` uses `split_coprime` and `derivative_fiber_power_point` after the substitution W=a+R(Y+Zᵖ).
2. In ExpansionWeight, `second_shift_product` retains μ(Q) in the single branch even though the first slope is QR. For a negative monic multiplier it calls `reflected_mobius_product`, which uses −Y and −Z. `split_weight_expansion` uses the actual two Wronskians, the sentinel 1 for the unused numerator, and an empty sum if the second numerator vanishes. The regular label excludes a vanishing first numerator. The degree estimates use a monic point of the fiber and allow a high-degree second intercept.
3. In ExpansionProduct, `regular_product_expansion` forms U from primes where both local exponents are positive. Its squarefree product L divides both numerators and is coprime to QR. Regularity forces deg L < s. If all ordinary odd primes of the first numerator lay in U, their product would divide L, contradicting the label > s. Fix one such prime outside U. Its second exponent is zero and it does not divide T.
4. In ExpansionLocal, `fiber_factor_holes` expresses the local factor outside U as one optional odd sign and two optional exclusions. The first even power and target gate share the first translated root. The second even power uses its own root. Neither exclusion is active at the fixed prime. The product on U is periodic modulo L, with absolute value at most one.
5. In ExpansionGates, `expansion_of_exclusions` sums over residues modulo L and subsets of at most 2ω(F) indexed gates. This fits the 3ω(F) budget. `congruence_piece` assigns zero to inconsistent choices. Otherwise it uses one satisfying point and the product of the distinct selected primes together with U. This counts repeated restrictions at one prime only once in the modulus.
6. In ExpansionSlice, `slice_reindex` gives the exact smaller box. `slice_piece` bounds a large deletion by cardinality (at most one point for a modulus of degree at least t). For a smaller deletion it evaluates all signs at primes dividing the modulus as constants. The protected prime survives, so the product of signs with invertible slopes is nonempty. This supplies precisely the input of `primitive_piece_of_local_signs`.
