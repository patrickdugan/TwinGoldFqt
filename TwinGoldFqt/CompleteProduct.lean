import TwinGoldFqt.ResidueCharacters

/-!
The full product-space average of independent local functions is an
actual finite quotient average, by CRT over the distinct monic primes.
This is the arithmetic factorization of the complete mean in Lemma 3.
It does not establish the geometric comparison between this complete
space and a low-degree affine subspace of polynomials.
-/
namespace TwinGoldFqt

noncomputable section

theorem normalized_product_mean {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : ι → Type*) [∀ i, Fintype (L i)] (u : ∀ i, L i → ℝ) :
    (∑ x : (∀ i, L i), ∏ i, u i (x i)) / (Fintype.card (∀ i, L i) : ℝ) =
      ∏ i, (∑ x : L i, u i x) / (Fintype.card (L i) : ℝ) := by
  classical
  rw [← Fintype.prod_sum u,Fintype.card_pi,Nat.cast_prod,Finset.prod_div_distrib]

theorem normalized_product_mean_equiv {ι U : Type*} [Fintype ι] [DecidableEq ι] [Fintype U]
    (L : ι → Type*) [∀ i, Fintype (L i)] (e : U ≃ (∀ i, L i))
    (u : ∀ i, L i → ℝ) :
    (∑ x : U, ∏ i, u i (e x i)) / (Fintype.card U : ℝ) =
      ∏ i, (∑ x : L i, u i x) / (Fintype.card (L i) : ℝ) := by
  classical
  have he : (∑ x : U, ∏ i, u i (e x i)) =
      ∑ x : (∀ i, L i), ∏ i, u i (x i) := e.sum_comp (fun x : (∀ i, L i) => ∏ i, u i (x i))
  rw [he,Fintype.card_congr e,normalized_product_mean L u]

variable (K : Type*) [Field K] [Fintype K]

def completeModulus (S : Finset (Polynomial K)) : Polynomial K :=
  ∏ P ∈ S, P

theorem completeModulus_monic (S : Finset (Polynomial K))
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P) :
    (completeModulus K S).Monic := by
  unfold completeModulus
  exact Polynomial.monic_prod_of_monic S _ (fun P hP => (hS P hP).1)

theorem completePrimes_pairwise (S : Finset (Polynomial K))
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P) :
    (S : Set (Polynomial K)).Pairwise IsCoprime := by
  intro P hP R hR hne
  have hp := hS P hP
  have hr := hS R hR
  rcases hp.2.isCoprime_or_dvd R with hc | hd
  · exact hc
  · have ha := (hp.2.dvd_irreducible_iff_associated hr.2).mp hd
    exact (hne (Polynomial.eq_of_monic_of_associated hp.1 hr.1 ha)).elim

/-- The product ideal is the intersection because the distinct
monic prime divisors are pairwise coprime. -/
theorem completeModulus_span (S : Finset (Polynomial K))
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P) :
    Ideal.span ({completeModulus K S} : Set (Polynomial K)) =
      ⨅ P : S, Ideal.span ({(P : Polynomial K)} : Set (Polynomial K)) := by
  classical
  apply Ideal.ext
  intro x
  rw [Ideal.mem_span_singleton,Submodule.mem_iInf]
  constructor
  · intro hd P
    apply Ideal.mem_span_singleton.mpr
    apply dvd_trans _ hd
    unfold completeModulus
    exact Finset.dvd_prod_of_mem (fun R : Polynomial K => R) P.property
  · intro hd
    unfold completeModulus
    exact Finset.prod_dvd_of_coprime (s := id) (completePrimes_pairwise K S hS)
      (fun P hP => Ideal.mem_span_singleton.mp (hd ⟨P,hP⟩))

/-- Actual CRT over the squarefree polynomial modulus, including the
empty prime set (whose quotient by 1 is a singleton). -/
def completeCRT (S : Finset (Polynomial K))
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P) :
    AdjoinRoot (completeModulus K S) ≃+* ∀ P : S, AdjoinRoot (P : Polynomial K) := by
  classical
  have hp : Pairwise (fun i j : S =>
      IsCoprime (Ideal.span ({(i : Polynomial K)} : Set (Polynomial K)))
                (Ideal.span ({(j : Polynomial K)} : Set (Polynomial K)))) := by
    intro i j hij
    apply (Ideal.isCoprime_span_singleton_iff _ _).mpr
    exact completePrimes_pairwise K S hS i.property j.property
      (fun he => hij (Subtype.ext he))
  exact (Ideal.quotEquivOfEq (completeModulus_span K S hS)).trans
    (Ideal.quotientInfRingEquivPiQuotient
      (fun P : S => Ideal.span ({(P : Polynomial K)} : Set (Polynomial K))) hp)

theorem completeCRT_mk (S : Finset (Polynomial K))
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P) (x : Polynomial K) (P : S) :
    completeCRT K S hS (AdjoinRoot.mk (completeModulus K S) x) P =
      AdjoinRoot.mk (P : Polynomial K) x := by
  rfl

def quotientFintype (P : Polynomial K) (hm : P.Monic) : Fintype (AdjoinRoot P) :=
  Fintype.ofEquiv (Fin P.natDegree → K) (residueEquiv K P hm).symm

/-- Average of the lifted local weights over the actual quotient. -/
def completeQuotientMean (S : Finset (Polynomial K))
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    (u : ∀ P : S, AdjoinRoot (P : Polynomial K) → ℝ) : ℝ := by
  classical
  letI : Fintype (AdjoinRoot (completeModulus K S)) :=
    quotientFintype K _ (completeModulus_monic K S hS)
  exact (∑ x : AdjoinRoot (completeModulus K S),
      ∏ P : S, u P (completeCRT K S hS x P)) /
    (Fintype.card (AdjoinRoot (completeModulus K S)) : ℝ)

/-- The product of the individual complete local averages. -/
def completeProductMean (S : Finset (Polynomial K))
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    (u : ∀ P : S, AdjoinRoot (P : Polynomial K) → ℝ) : ℝ := by
  classical
  letI : ∀ P : S, Fintype (AdjoinRoot (P : Polynomial K)) :=
    fun P => quotientFintype K _ (hS P P.property).1
  exact ∏ P : S, (∑ x : AdjoinRoot (P : Polynomial K), u P x) /
    (Fintype.card (AdjoinRoot (P : Polynomial K)) : ℝ)

/-- Complete arithmetic product formula with actual residue fields.
Neither independence nor the size of the full product is an axiom. -/
theorem completeQuotientMean_eq_product (S : Finset (Polynomial K))
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    (u : ∀ P : S, AdjoinRoot (P : Polynomial K) → ℝ) :
    completeQuotientMean K S hS u = completeProductMean K S hS u := by
  classical
  letI : Fintype (AdjoinRoot (completeModulus K S)) :=
    quotientFintype K _ (completeModulus_monic K S hS)
  letI : ∀ P : S, Fintype (AdjoinRoot (P : Polynomial K)) :=
    fun P => quotientFintype K _ (hS P P.property).1
  exact normalized_product_mean_equiv
    (fun P : S => AdjoinRoot (P : Polynomial K)) (completeCRT K S hS).toEquiv u

#print axioms normalized_product_mean
#print axioms normalized_product_mean_equiv
#print axioms completeModulus_monic
#print axioms completePrimes_pairwise
#print axioms completeModulus_span
#print axioms completeCRT
#print axioms completeCRT_mk
#print axioms completeQuotientMean_eq_product

end
end TwinGoldFqt
