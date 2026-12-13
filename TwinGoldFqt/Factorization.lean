import TwinGoldFqt.DegreeBins

/-!
Canonical squarefree-factor data for the arithmetic count in Section 5.
Use Mathlib's normalizedFactors multiset; a factor of multiplicity e
contributes once to the parity support if e is odd and e/2 times to Y.
The only degree/nonzero assumptions on D1 are stated explicitly.
-/
namespace TwinGoldFqt

open UniqueFactorizationMonoid

noncomputable section

variable (K : Type*) [Field K] [Fintype K]

def factorSupport (f : Polynomial K) : Finset (Polynomial K) := by
  classical
  exact (normalizedFactors f).toFinset

def factorMultiplicity (f P : Polynomial K) : ℕ := by
  classical
  exact (normalizedFactors f).count P

theorem factorSupport_monic_prime (f P : Polynomial K)
    (hP : P ∈ factorSupport K f) : P.Monic ∧ Prime P := by
  classical
  have hm : P ∈ normalizedFactors f := Multiset.mem_toFinset.mp hP
  have hp := prime_of_normalized_factor P hm
  have hn := normalize_normalized_factor P hm
  have hmonic := Polynomial.monic_normalize hp.ne_zero
  rw [hn] at hmonic
  exact ⟨hmonic,hp⟩

theorem factorSupport_eq_primeDivisors (f : Polynomial K) (hf : f ≠ 0) :
    factorSupport K f = primeDivisors K f := by
  classical
  ext P
  constructor
  · intro hP
    have hp := factorSupport_monic_prime K f P hP
    have hd := dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.mp hP)
    have hn := Polynomial.natDegree_le_of_dvd hd hf
    unfold primeDivisors
    exact Finset.mem_biUnion.mpr ⟨P.natDegree, Finset.mem_range.mpr (by omega),
      Finset.mem_filter.mpr ⟨(mem_monics_iff K _ _).mpr ⟨hp.1,rfl⟩,
        hp.2.irreducible,hd⟩⟩
  · intro hP
    have hp := primeDivisor_properties K f P hP
    obtain ⟨R,hR,ha⟩ := exists_mem_normalizedFactors_of_dvd hf hp.2.1 hp.2.2
    have hRs : R ∈ factorSupport K f := Multiset.mem_toFinset.mpr hR
    have he := Polynomial.eq_of_monic_of_associated hp.1
      (factorSupport_monic_prime K f R hRs).1 ha
    rw [he]
    exact hRs

theorem factor_product (f : Polynomial K) :
    Polynomial.C f.leadingCoeff *
      (∏ P ∈ factorSupport K f, P ^ factorMultiplicity K f P) = f := by
  classical
  unfold factorSupport factorMultiplicity
  rw [← Finset.prod_multiset_count]
  exact Polynomial.leadingCoeff_mul_prod_normalizedFactors f

/-- Supply the formerly abstract prime-power factorization of any monic Q. -/
def canonicalPrimePowers (Q : Polynomial K) (hQ : Q.Monic) :
    PrimePowerFactorization K Q := by
  classical
  refine ⟨factorSupport K Q, factorMultiplicity K Q, factorSupport_monic_prime K Q, ?_, ?_⟩
  · intro P hP
    exact Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hP)
  · have h := factor_product K Q
    rw [hQ.leadingCoeff, map_one, one_mul] at h
    exact h

def oddFactors (f : Polynomial K) : Finset (Polynomial K) := by
  classical
  exact (factorSupport K f).filter (fun P => factorMultiplicity K f P % 2 = 1)

def ordinaryFactors (H f : Polynomial K) : Finset (Polynomial K) := by
  classical
  exact (oddFactors K f).filter (fun P => P ∉ primeDivisors K H)

def exceptionalFactors (H f : Polynomial K) : Finset (Polynomial K) := by
  classical
  exact (oddFactors K f).filter (fun P => P ∈ primeDivisors K H)

def canonicalPart (H f : Polynomial K) : Polynomial K :=
  ∏ P ∈ ordinaryFactors K H f, P

def canonicalRoot (f : Polynomial K) : Polynomial K :=
  ∏ P ∈ factorSupport K f, P ^ (factorMultiplicity K f P / 2)

theorem oddFactors_subset (f : Polynomial K) :
    oddFactors K f ⊆ factorSupport K f := by
  classical
  exact Finset.filter_subset _ _

theorem canonicalPart_monic (H f : Polynomial K) :
    (canonicalPart K H f).Monic := by
  classical
  apply Polynomial.monic_prod_of_monic
  intro P hP
  exact (factorSupport_monic_prime K f P
    (oddFactors_subset K f (Finset.mem_filter.mp hP).1)).1

theorem canonicalRoot_monic (f : Polynomial K) :
    (canonicalRoot K f).Monic := by
  classical
  apply Polynomial.monic_prod_of_monic
  intro P hP
  exact (factorSupport_monic_prime K f P hP).1.pow _

theorem parity_power {M : Type*} [CommMonoid M] (P : M) (e : ℕ) :
    P ^ e = (if e % 2 = 1 then P else 1) * (P ^ (e / 2)) ^ 2 := by
  have he := Nat.mod_add_div e 2
  rw [← pow_mul]
  by_cases h : e % 2 = 1
  · rw [if_pos h]
    calc
      P ^ e = P ^ (1 + (e / 2) * 2) := by congr 1; omega
      _ = P * P ^ ((e / 2) * 2) := by rw [pow_add, pow_one]
  · rw [if_neg h, one_mul]
    congr 1
    omega

theorem parity_product (f : Polynomial K) :
    (∏ P ∈ factorSupport K f, P ^ factorMultiplicity K f P) =
      (∏ P ∈ oddFactors K f, P) * (canonicalRoot K f)^2 := by
  classical
  calc
    _ = ∏ P ∈ factorSupport K f,
        (if factorMultiplicity K f P % 2 = 1 then P else 1) *
          (P ^ (factorMultiplicity K f P / 2))^2 := by
      apply Finset.prod_congr rfl
      intro P _
      exact parity_power P _
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_pow]
      unfold oddFactors canonicalRoot
      rw [Finset.prod_filter]

theorem parity_support_split (H f : Polynomial K) :
    canonicalPart K H f * (∏ P ∈ exceptionalFactors K H f, P) =
      ∏ P ∈ oddFactors K f, P := by
  classical
  unfold canonicalPart ordinaryFactors exceptionalFactors
  simpa only [not_not] using
    Finset.prod_filter_mul_prod_filter_not (oddFactors K f)
      (fun P => P ∉ primeDivisors K H) (fun P => P)

theorem canonical_factorization (H f : Polynomial K) :
    f = (Polynomial.C f.leadingCoeff * canonicalPart K H f *
      (∏ P ∈ exceptionalFactors K H f, P)) * (canonicalRoot K f)^2 := by
  have h := factor_product K f
  rw [parity_product K f, ← parity_support_split K H f] at h
  calc
    f = Polynomial.C f.leadingCoeff *
        ((canonicalPart K H f * (∏ P ∈ exceptionalFactors K H f, P)) *
          (canonicalRoot K f)^2) := h.symm
    _ = _ := by ring

/-- A finite product of distinct monic primes is squarefree. -/
theorem squarefree_monic_prime_product (s : Finset (Polynomial K))
    (hp : ∀ P ∈ s, P.Monic ∧ Prime P) : Squarefree (∏ P ∈ s, P) := by
  classical
  have hm := Polynomial.monic_prod_of_monic s (fun P => P)
    (fun P hP => (hp P hP).1)
  apply (squarefree_iff_nodup_normalizedFactors hm.ne_zero).mpr
  have he : (∏ P ∈ s, P) = s.val.prod := by
    rw [Finset.prod_eq_multiset_prod]
    change (s.val.map id).prod = s.val.prod
    rw [Multiset.map_id]
  have hf : normalizedFactors s.val.prod = s.val.map normalize :=
    normalizedFactors_prod_eq s.val (fun P hP => (hp P hP).2.irreducible)
  have hmap : s.val.map normalize = s.val := by
    calc
      _ = s.val.map id := Multiset.map_congr rfl
        (fun P hP => (hp P hP).1.normalize_eq_self)
      _ = _ := Multiset.map_id _
  rw [he,hf,hmap]
  exact s.nodup

theorem canonical_prefactor_squarefree (H f : Polynomial K) (hf : f ≠ 0) :
    Squarefree (Polynomial.C f.leadingCoeff * canonicalPart K H f *
      (∏ P ∈ exceptionalFactors K H f, P)) := by
  classical
  have hS : Squarefree (∏ P ∈ oddFactors K f, P) :=
    squarefree_monic_prime_product K (oddFactors K f) (fun P hP =>
      factorSupport_monic_prime K f P (oddFactors_subset K f hP))
  have hu : IsUnit (Polynomial.C f.leadingCoeff) :=
    (isUnit_iff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hf)).map Polynomial.C
  have hrel : IsRelPrime (Polynomial.C f.leadingCoeff)
      (∏ P ∈ oddFactors K f, P) :=
    fun x hx _ => isUnit_of_dvd_unit hx hu
  have he : Polynomial.C f.leadingCoeff * canonicalPart K H f *
      (∏ P ∈ exceptionalFactors K H f, P) =
        Polynomial.C f.leadingCoeff * (∏ P ∈ oddFactors K f, P) := by
    rw [mul_assoc, parity_support_split K H f]
  rw [he]
  exact squarefree_mul_iff.mpr ⟨hrel,hu.squarefree,hS⟩

theorem canonicalRoot_degree (H f : Polynomial K) (hf : f ≠ 0) :
    2 * (canonicalRoot K f).natDegree ≤ f.natDegree := by
  have hd : (canonicalRoot K f)^2 ∣ f := by
    refine ⟨Polynomial.C f.leadingCoeff * canonicalPart K H f *
      (∏ P ∈ exceptionalFactors K H f, P), ?_⟩
    exact (canonical_factorization K H f).trans (mul_comm _ _)
  have h := Polynomial.natDegree_le_of_dvd hd hf
  rw [Polynomial.natDegree_pow] at h
  exact h

/-- Instantiate every fixed-A record for the actual nonzero D1
polynomial using the normalized factorization. -/
def canonicalDegreeData (Q H V : Polynomial K) (d : ℕ)
    (S : Finset (Polynomial K))
    (hnonzero : ∀ r ∈ S, Q^2*r+V ≠ 0)
    (hdegree : ∀ r ∈ S, (Q^2*r+V).natDegree ≤ 2*Q.natDegree+d) :
    DegreeBinData K Q H V d S := by
  classical
  refine ⟨fun r => canonicalPart K H (Q^2*r+V), ?_, ?_⟩
  · intro r _
    exact canonicalPart_monic K H _
  · intro A
    refine ⟨fun r => (Q^2*r+V).leadingCoeff,
      fun r => exceptionalFactors K H (Q^2*r+V),
      fun r => canonicalRoot K (Q^2*r+V), ?_, ?_, ?_, ?_⟩
    · intro r hr P hP
      exact (Finset.mem_filter.mp hP).2
    · intro r hr
      have hh := Finset.mem_filter.mp hr
      have he : canonicalPart K H (Q^2*r+V) = A := hh.2
      rw [← he]
      exact canonical_prefactor_squarefree K H _ (hnonzero r hh.1)
    · intro r hr
      have hh := Finset.mem_filter.mp hr
      have h := canonicalRoot_degree K H _ (hnonzero r hh.1)
      have hd := hdegree r hh.1
      change (canonicalRoot K (Q^2*r+V)).natDegree ≤ Q.natDegree + d/2
      omega
    · intro r hr
      have he : canonicalPart K H (Q^2*r+V) = A :=
        (Finset.mem_filter.mp hr).2
      rw [← he]
      exact canonical_factorization K H _

/-- No existential factorization or fixed-A representation is an
input here. The polynomial nonzero/degree conditions still must be
established for the manuscript's actual derivative set. -/
theorem canonical_degree_bin_uniform (eta : ℝ) (heta : 0 < eta)
    (hq : 2 ≤ fieldSize K) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (n d nu : ℕ) (Q H V : Polynomial K)
      (hQ : Q.Monic), H ≠ 0 → Q.natDegree ≤ 2*n → H.natDegree ≤ 2*n →
      ∀ S : Finset (Polynomial K),
      (∀ r ∈ S, Q^2*r+V ≠ 0) →
      (∀ r ∈ S, (Q^2*r+V).natDegree ≤ 2*Q.natDegree+d) →
      ((degreeBin K S (fun r => canonicalPart K H (Q^2*r+V)) nu).card : ℝ) ≤
        A * qpow (fieldSize K) ((d : ℝ)/2 + eta*(n : ℝ) + (nu : ℝ)) := by
  obtain ⟨A,hA,ha⟩ := degree_bin_uniform K eta heta hq
  refine ⟨A,hA,?_⟩
  intro n d nu Q H V hQ hH hdQ hdH S hnonzero hdegree
  exact ha n d nu Q H V hQ hH hdQ hdH (canonicalPrimePowers K Q hQ) S
    (canonicalDegreeData K Q H V d S hnonzero hdegree)

#print axioms factorSupport_monic_prime
#print axioms factorSupport_eq_primeDivisors
#print axioms factor_product
#print axioms canonicalPrimePowers
#print axioms canonicalPart_monic
#print axioms canonicalRoot_monic
#print axioms parity_power
#print axioms parity_product
#print axioms parity_support_split
#print axioms canonical_factorization
#print axioms squarefree_monic_prime_product
#print axioms canonical_prefactor_squarefree
#print axioms canonicalRoot_degree
#print axioms canonicalDegreeData
#print axioms canonical_degree_bin_uniform

end
end TwinGoldFqt
