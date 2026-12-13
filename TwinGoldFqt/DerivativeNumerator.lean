import TwinGoldFqt.Factorization

/-!
The concrete numerator used by the existing derivative-count interface:
D1(r) = Q^2 r + Q u' - Q' u.
Derive its degree bound and isolate the possible zero numerator.
The exceptional zero contributes at most one derivative value; its
character-sum contribution must be accounted for separately.
-/
namespace TwinGoldFqt

noncomputable section

variable (K : Type*) [Field K] [Fintype K]

def derivativeOffset (Q u : Polynomial K) : Polynomial K :=
  Q * u.derivative - Q.derivative * u

def derivativeNumerator (Q u r : Polynomial K) : Polynomial K :=
  Q^2 * r + derivativeOffset K Q u

theorem derivative_value_degree (d : ℕ) (r : Polynomial K)
    (hr : r ∈ derivativeValues K d) : r.natDegree ≤ d := by
  classical
  unfold derivativeValues at hr
  obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hr
  have h := Polynomial.natDegree_derivative_le f
  rw [((mem_monics_iff K d f).mp hf).2] at h
  omega

theorem derivativeOffset_degree (Q u : Polynomial K)
    (hu : u.natDegree ≤ Q.natDegree) :
    (derivativeOffset K Q u).natDegree ≤ 2 * Q.natDegree := by
  have h1 : (Q * u.derivative).natDegree ≤ Q.natDegree + u.derivative.natDegree :=
    Polynomial.natDegree_mul_le
  have h2 : (Q.derivative * u).natDegree ≤ Q.derivative.natDegree + u.natDegree :=
    Polynomial.natDegree_mul_le
  have h3 := Polynomial.natDegree_derivative_le Q
  have h4 := Polynomial.natDegree_derivative_le u
  unfold derivativeOffset
  exact (Polynomial.natDegree_sub_le _ _).trans
    (max_le (by omega) (by omega))

theorem derivativeNumerator_degree (d : ℕ) (Q u r : Polynomial K)
    (hu : u.natDegree ≤ Q.natDegree) (hr : r ∈ derivativeValues K d) :
    (derivativeNumerator K Q u r).natDegree ≤ 2 * Q.natDegree + d := by
  have h1 : (Q^2 * r).natDegree ≤ (Q^2).natDegree + r.natDegree :=
    Polynomial.natDegree_mul_le
  rw [Polynomial.natDegree_pow] at h1
  have h2 := derivative_value_degree K d r hr
  have h3 := derivativeOffset_degree K Q u hu
  unfold derivativeNumerator
  exact Polynomial.natDegree_add_le_of_degree_le (by omega) (by omega)

theorem derivativeNumerator_injective (Q u : Polynomial K) (hQ : Q ≠ 0) :
    Function.Injective (derivativeNumerator K Q u) := by
  intro r s h
  unfold derivativeNumerator at h
  exact mul_left_cancel₀ (pow_ne_zero 2 hQ) (add_right_cancel h)

def regularDerivatives (d : ℕ) (Q u : Polynomial K) : Finset (Polynomial K) := by
  classical
  exact (derivativeValues K d).filter (fun r => derivativeNumerator K Q u r ≠ 0)

def zeroNumeratorDerivatives (d : ℕ) (Q u : Polynomial K) : Finset (Polynomial K) := by
  classical
  exact (derivativeValues K d).filter (fun r => derivativeNumerator K Q u r = 0)

theorem zeroNumeratorDerivatives_card (d : ℕ) (Q u : Polynomial K) (hQ : Q ≠ 0) :
    (zeroNumeratorDerivatives K d Q u).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro r hr s hs
  have hr' := (Finset.mem_filter.mp hr).2
  have hs' := (Finset.mem_filter.mp hs).2
  exact derivativeNumerator_injective K Q u hQ (hr'.trans hs'.symm)

theorem derivative_partition_card (d : ℕ) (Q u : Polynomial K) :
    (zeroNumeratorDerivatives K d Q u).card + (regularDerivatives K d Q u).card =
      (derivativeValues K d).card := by
  classical
  unfold zeroNumeratorDerivatives regularDerivatives
  exact Finset.filter_card_add_filter_neg_card_eq_card
    (s := derivativeValues K d) (fun r => derivativeNumerator K Q u r = 0)

theorem canonicalPart_degree_le (H f : Polynomial K) (hf : f ≠ 0) :
    (canonicalPart K H f).natDegree ≤ f.natDegree := by
  apply Polynomial.natDegree_le_of_dvd _ hf
  refine ⟨Polynomial.C f.leadingCoeff *
      (∏ P ∈ exceptionalFactors K H f, P) * (canonicalRoot K f)^2, ?_⟩
  calc
    f = (Polynomial.C f.leadingCoeff * canonicalPart K H f *
      (∏ P ∈ exceptionalFactors K H f, P)) * (canonicalRoot K f)^2 :=
      canonical_factorization K H f
    _ = _ := by ring

/-- The concrete nonzero derivative set satisfies the uniform degree-bin
bound. No factorization, numerator degree, or nonzero witness remains
a hypothesis; the zero case has been explicitly removed from the set. -/
theorem regular_derivative_bin_uniform (eta : ℝ) (heta : 0 < eta)
    (hq : 2 ≤ fieldSize K) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (n d nu : ℕ) (Q H u : Polynomial K),
      Q.Monic → H ≠ 0 → Q.natDegree ≤ 2*n → H.natDegree ≤ 2*n →
      u.natDegree ≤ Q.natDegree →
      ((degreeBin K (regularDerivatives K d Q u)
        (fun r => canonicalPart K H (derivativeNumerator K Q u r)) nu).card : ℝ) ≤
        A * qpow (fieldSize K) ((d : ℝ)/2 + eta*(n : ℝ) + (nu : ℝ)) := by
  classical
  obtain ⟨A,hA,ha⟩ := canonical_degree_bin_uniform K eta heta hq
  refine ⟨A,hA,?_⟩
  intro n d nu Q H u hQ hH hdQ hdH hu
  apply ha n d nu Q H (derivativeOffset K Q u) hQ hH hdQ hdH (regularDerivatives K d Q u)
  · intro r hr
    exact (Finset.mem_filter.mp hr).2
  · intro r hr
    exact derivativeNumerator_degree K d Q u r hu (Finset.mem_filter.mp hr).1

#print axioms derivative_value_degree
#print axioms derivativeOffset_degree
#print axioms derivativeNumerator_degree
#print axioms derivativeNumerator_injective
#print axioms zeroNumeratorDerivatives_card
#print axioms derivative_partition_card
#print axioms canonicalPart_degree_le
#print axioms regular_derivative_bin_uniform

end
end TwinGoldFqt
