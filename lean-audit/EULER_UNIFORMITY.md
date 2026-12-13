# Finite majorant route to uniform Euler coefficients

Status: mathematical proof note and independently executed finite regression, not a new Lean declaration. Based on 285f83ee691abc4e5a8b2ef5ca9023dc5ad7b5e1. Keep the active draft branch and toolchain unchanged while its axiom audit runs. Root and touched-directory AGENTS.md returned 404.

## Statement and precise constants

Fix a finite field of cardinality q >= 4, and a nonzero polynomial h. Write a_j = eulerCoeff K h j, b_j = eulerHCoeff K h j, b_{-1}=0, and omega(h) for the cardinality of primeDivisors K h. Let R = sqrt(q), s = q^(1/4), rho = s/R, and

    B(q) = exp(4/(sqrt(q)-1)),
    D(q) = (1+s)/(1-rho)^2.

Then

    sum_{j>=0} |b_j| R^j <= B(q) 2^omega(h),
    sum_{j>=0} j |a_j| s^j <= D(q) B(q) 2^omega(h),
    sum_{j>=0} j a_j = -singularSeries K h.

The second bound, together with SmallFactors.two_pow_prime_count_uniform at eta=1/32, gives the required EulerCoefficientInput.weightedUniform for deg h < n; the same estimate covers a nonzero target T of degree n, since the existing small-factor theorem permits degree <= 2n. Constants depend on q, not on h or n. q >= 4 is sufficient for this note, and is much weaker than the manuscript field-size assumption. It does not address the slope-minus-one geometric comparison.

## Proof by finite truncations

The actual arithmetic identity EulerArithmetic.eulerHCoeff_arithmetic, once kernel-checked, identifies b_j as q^(-j) times the sum over monic f of degree j of the multiplicative weight

    w_h(f) = product_{P|f} c_P,
    c_P = 1 if P|h, and -1/(Q_P-1) otherwise,
    Q_P = q^deg P.

The local coefficient formula follows immediately from 1+eulerStep. For a finite set S of monic irreducibles define the finite product of power series

    H_S(z) = product_{P in S} [1 + c_P sum_{e>=1} (z^deg P/Q_P)^e].

For S_N containing all monic irreducibles of degree <= N, the coefficient b_j of degree j <= N equals that of H_{S_N}, by unique factorization. At a fixed degree there are only finitely many exponent assignments. No infinite product identity is required for this coefficient equality.

Put u_P = (R/q)^deg P = q^(-deg P/2). For each local series the sum of absolute coefficients weighted at R is

    L_P = 1 + |c_P| u_P/(1-u_P).

For a finite S, expanding by independent nonnegative exponent choices (or multiplying degree-truncated polynomials and using the geometric-series bound) gives

    sum_{j<=N} |[z^j] H_S| R^j <= product_{P in S} L_P = M_S.

If P divides h, L_P = 1/(1-u_P) <= 2. Otherwise, writing m=deg P,

    L_P - 1 = q^(-m/2)/((q^m-1)(1-q^(-m/2))) <= 4 q^(-3m/2).

There are at most q^m monic irreducibles of degree m, by monics_card. Since 1+x <= exp(x) for x>=0,

    product_{P in S} L_P <= 2^omega(h) exp(4 sum_{m>=1} q^(-m/2))
                          = 2^omega(h) B(q).

Apply this to S_N for each N. The uniform boundedness of the nonnegative partial sums establishes the first summability assertion and its explicit bound. This proof uses only finite polynomial factorization, finite product expansion, real geometric series and a monotone limit. It avoids constructing a Banach algebra of power series.

Now a_j=b_j-b_{j-1}. For all N, triangle inequality gives

    sum_{j=0}^N j |a_j| s^j
    <= sum_{j=0}^N |b_j| R^j (j rho^j)
       + sum_{j=0}^{N-1} |b_j| R^j ((j+1)s rho^j)
    <= D(q) sum_{j=0}^N |b_j| R^j,

because j rho^j <= 1/(1-rho)^2 and (j+1)rho^j <= 1/(1-rho)^2, by the nonnegative geometric derivative series (equivalently the convolution of two geometric series). This proves the second assertion by monotone limit. Since s>=1, the derivative series itself is absolutely summable.

## Identify the sum without formal differentiation

For finite S, H_S(1) is an absolutely convergent finite product of geometric series. Its value is the finite product of singularFactor K h P: a regular factor equals 1-1/(Q_P-1)^2 and an exceptional factor equals 1/(1-1/Q_P).

For S_N as above, let d_{N,j} be its coefficient. The uniform finite-product majorant gives the bound on all partial sums of |d_{N,j}|R^j, hence

    |H_{S_N}(1) - sum_{j=0}^N b_j| <= R^(-N-1) B(q) 2^omega(h).

This follows by absolute convergence, since d_{N,j}=b_j through N. The sets S_N are cofinal among finite sets of monic irreducibles. Factors outside this prime index set are one. Once SingularConvergence.singularSeries_convergent_pos is verified, its HasProd component implies H_{S_N}(1) tends to singularSeries K h. Thus sum b_j equals singularSeries K h.

Finally, finite Abel summation gives, exactly,

    sum_{j=0}^N j a_j = N b_N - sum_{j=0}^{N-1} b_j.

The bound on |b_N| implies N b_N tends to zero because R>1. Passing to the limit proves the third assertion. This route needs no analytic differentiation lemma.

## Lean integration ledger

1. Reuse EulerArithmetic.eulerHCoeff_arithmetic and derive the local c_P formula.
2. Construct a finite degree-filtered prime set and encode prime exponent vectors through N. Prove coefficient identification by unique factorization, grouping by degree. A coefficient-by-coefficient finite product induction is an alternative.
3. Prove the absolute coefficient bound by finite sums and products; bound the finite prime factors via prime counts, the exponential inequality, and the geometric series. Use bounded nonnegative sums for summability.
4. Apply the elementary first-difference bound and the already available uniform small-factor theorem. For the singular value, establish cofinality of the degree-filtered sets and the displayed tail bound; finish with finite Abel summation.
5. Instantiate EulerCoefficientInput, print axioms, and compile all modules before adding to the verified count. For the related external formalization, see AxiomMath/LeanEval-solutions at 88fe48fb09ede5083add0877f1b2247f68c7a5dd, ChowlaDraft/{RegularizedLocalCoefficients,PrimePowerEulerSummability,RegularizedEulerIdentity,SingularCoefficientAbel}.lean. Its fixed-h convergence theorems alone do not supply this uniform bound.

This is a candidate route on the existing Lean 4.19.0 toolchain, not a successful port. The geometry, Pellet/resultant transport, Goldbach analytic estimates and final semantic audit remain separately blocked. No author notification or change to draft readiness.

## Reproducibility

Run python3 lean-audit/euler_uniform_check.py. It compares exact rational coefficients obtained by enumerating actual monics with the independent truncated local-product calculation, and checks the finite norm, singular-value tail, Abel identity, and derivative majorant, using rational radii R=2, s=7/4 in both fields. These satisfy 1<s<R<=sqrt(q) and s>=q^(1/4) in the tested fields. The local run produced:

    {'q': 5, 'N': 4, 'primes': 205, 'targets': 5, 'checks': 25}
    {'q': 7, 'N': 3, 'primes': 140, 'targets': 5, 'checks': 25}

These 50 finite checks do not prove any asymptotic or Lean statement. No local Lean or Lake executable was found; shell git ls-remote fails with Could not resolve host: github.com. No standalone Git bundle is claimed. The upstream audit CI was still running at inspection, with independent enumeration and the Lean action step passing, and explicit module/axiom recheck in progress. The note is kept on a separate branch to avoid starting a competing audit or changing the existing draft PR.
