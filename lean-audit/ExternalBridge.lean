import TwinGoldFqt.OddSupport
import LeanEval.Chowla.ChowlaDraft.PrimeProgressionBound
import LeanEval.Chowla.ChowlaDraft.ReciprocalCancellation

/-! Optional cross-project check against LeanEval-solutions 88fe48fb.
Only the primitive character bound and the long comparison are inputs. -/

namespace TwinGoldFqt
open ChowlaAndTwinPrimeOverFqT
variable (K : Type*) [Field K] [Fintype K]

omit [Field K] in
theorem reciprocal_threshold (p : ℕ) (hf : FieldSizeHypothesis K p) :
    128 ≤ (Nat.card K : ℝ) := by
  have hp : 3 ≤ p := by
    have := hf.1.two_le
    obtain ⟨k,hk⟩ := hf.2.1
    omega
  rw [Nat.card_eq_fintype_card]
  change 128 ≤ fieldSize K
  have hq : paperBase p ^ 2 < fieldSize K := hf.2.2
  nlinarith only [hq, paper_base_large p hp, sq_nonneg (paperBase p - 4096)]

theorem external_progression_of_primitive (p : ℕ) [CharP K p]
    (hf : FieldSizeHypothesis K p) {A : ℝ} (hA : 1 ≤ A)
    (hshort : PrimitiveQuadraticShortBound K A) :
    ExternalProgressionSaving K (1/50) := by
  let _ : Fact p.Prime := ⟨hf.1⟩
  obtain ⟨hpos,hlt,hq⟩ := progression_external_threshold K p hf
  have hrec := polynomialCorrectedReciprocalMobiusBound K (reciprocal_threshold K p hf)
  exact exists_primeProgression_power_saving_of_primitive hA hshort hrec hf.2.1 hpos hlt
    (by rw [Nat.card_eq_fintype_card]; exact hq)

theorem twin_and_goldbach_of_primitive_and_support [DecidableEq K] (p : ℕ) [CharP K p]
    (hf : FieldSizeHypothesis K p) {A : ℝ} (hA : 1 ≤ A)
    (hshort : PrimitiveQuadraticShortBound K A)
    (hlong : OddSupportComparison K p hf.1) :
    TheoremOne K ∧ (∃ c : ℝ, 0 < c ∧ PrimePairAsymptotic K c) ∧
      (∃ c : ℝ, 0 < c ∧ GoldbachAsymptotic K c) := by
  exact twin_and_goldbach_of_external_and_support K p hf
    (external_progression_of_primitive K p hf hA hshort) hlong

#print axioms reciprocal_threshold
#print axioms external_progression_of_primitive
#print axioms twin_and_goldbach_of_primitive_and_support
end TwinGoldFqt
