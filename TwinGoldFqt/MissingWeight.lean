import TwinGoldFqt.PropositionOne

/-! Discharge the elementary missing-prime-power degree bound on p. 3.
Each distinct monic irreducible divisor is counted at most once. -/

namespace TwinGoldFqt

noncomputable section

variable (K : Type*) [Field K] [Fintype K]

theorem primeDivisor_properties (g P : Polynomial K)
    (hP : P ∈ primeDivisors K g) : P.Monic ∧ Irreducible P ∧ P ∣ g := by
  classical
  unfold primeDivisors at hP
  obtain ⟨d, hd, hPd⟩ := Finset.mem_biUnion.mp hP
  have hh := Finset.mem_filter.mp hPd
  exact ⟨((mem_monics_iff K d P).mp hh.1).1, hh.2⟩

/-- A set of distinct monic irreducible divisors has total degree at
most the degree of any nonzero polynomial that all of them divide. -/
theorem distinct_divisor_degree_bound (s : Finset (Polynomial K))
    (g : Polynomial K) (hg : g ≠ 0)
    (h : ∀ P ∈ s, P.Monic ∧ Irreducible P ∧ P ∣ g) :
    s.sum (fun P => P.natDegree) ≤ g.natDegree := by
  classical
  have hpair : (s : Set (Polynomial K)).Pairwise (fun P Q => IsCoprime P Q) := by
    intro P hP Q hQ hne
    have hp := h P (Finset.mem_coe.mp hP)
    have hq := h Q (Finset.mem_coe.mp hQ)
    rcases hp.2.1.isCoprime_or_dvd Q with hc | hd
    · exact hc
    · have hassoc := (hp.2.1.dvd_irreducible_iff_associated hq.2.1).mp hd
      exact (hne (Polynomial.eq_of_monic_of_associated hp.1 hq.1 hassoc)).elim
  have hprod : (∏ P ∈ s, P) ∣ g := by
    exact Finset.prod_dvd_of_coprime (s := id) hpair (fun P hP => (h P hP).2.2)
  have hdeg := Polynomial.natDegree_le_of_dvd hprod hg
  have heq : (∏ P ∈ s, P).natDegree = s.sum (fun P => P.natDegree) :=
    Polynomial.natDegree_prod_of_monic (s := s) (f := fun P => P)
      (fun P hP => (h P hP).1)
  exact heq ▸ hdeg

theorem missingWeight_bounds (n : ℕ) (g : Polynomial K) (hg : g ≠ 0) :
    0 ≤ missingWeight K n g ∧ missingWeight K n g ≤ (g.natDegree : ℝ) := by
  classical
  let s := (primeDivisors K g).filter (fun P => P.natDegree ∣ n)
  change 0 ≤ s.sum (fun P => (P.natDegree : ℝ)) ∧
    s.sum (fun P => (P.natDegree : ℝ)) ≤ (g.natDegree : ℝ)
  have hd := distinct_divisor_degree_bound K s g hg (fun P hP =>
    primeDivisor_properties K g P (Finset.mem_filter.mp hP).1)
  refine ⟨Finset.sum_nonneg (fun P _ => by positivity), ?_⟩
  exact_mod_cast hd

theorem missingWeightInput_proved : MissingWeightInput K := by
  intro n g hg
  exact missingWeight_bounds K n g hg.1.ne_zero

/-- Proposition 1 with the paper's stated field hypothesis. The
remaining arithmetic input is exactly the mean identity. -/
theorem proposition_one_conditional (p : ℕ) [CharP K p]
    (hfield : FieldSizeHypothesis K p)
    (F : TraceFamily K) (hbase : BaseTraceInput K F)
    (hroot : RootCoverInput K F) (hunit : UnitGroupInput K F)
    (hmean : MeanIdentityInput K) :
    0 < paperDelta (fieldSize K) (paperBase p) ∧
      ShortProgression K (paperDelta (fieldSize K) (paperBase p)) := by
  have hp2 := hfield.1.two_le
  have hp3 : 3 ≤ p := by
    obtain ⟨k, hk⟩ := hfield.2.1
    omega
  exact proposition_one_of_inputs K p hp3 hfield.2.2 F hbase hroot hunit hmean
    (missingWeightInput_proved K)

#print axioms primeDivisor_properties
#print axioms distinct_divisor_degree_bound
#print axioms missingWeight_bounds
#print axioms missingWeightInput_proved
#print axioms proposition_one_conditional

end

end TwinGoldFqt
