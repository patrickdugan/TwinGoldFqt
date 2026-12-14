import TwinGoldFqt.ExternalBridge
import TwinGoldFqt.StatementAudit
import LeanEval.Chowla.ChowlaDraft.ShortInterval.Betti

/-! Full integration target. This file requires the geometric Stacks build.
The separate signature test passes the exact external statement as a hypothesis. -/
namespace TwinGoldFqt
open Polynomial ChowlaAndTwinPrimeOverFqT
open scoped Classical
universe u
variable (K : Type u) [Field K] [Fintype K]

theorem interval_betti_from_chowla (hodd : ringChar K ≠ 2) : IntervalBettiInput K := by
  intro E hm hs a t ht _
  exact ChowlaAndTwinPrimeOverFqT.exists_betti_bound hodd hm hs
    (lt_of_le_of_lt (Nat.zero_le _) ht) a t ht.le

theorem twin_and_goldbach_from_chowla (p : ℕ) [CharP K p] (hf : FieldSizeHypothesis K p) :
    TheoremOne K ∧ (∃ c : ℝ, 0 < c ∧ PrimePairAsymptotic K c) ∧
      (∃ c : ℝ, 0 < c ∧ GoldbachAsymptotic K c) := by
  have hodd : ringChar K ≠ 2 := by
    rw [CharP.ringChar_of_prime_eq_zero hf.1 (CharP.cast_eq_zero K p)]
    obtain ⟨k,hk⟩ := hf.2.1
    omega
  exact twin_and_goldbach_of_interval_betti K p hf (interval_betti_from_chowla K hodd)

/-- The progression exponent is existential here. Both long estimates
use the same saving and all constants precede the target. -/
theorem short_and_long_from_chowla (p : ℕ) [CharP K p] (hf : FieldSizeHypothesis K p) :
    (∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/4 ∧ ShortProgression K δ) ∧
    (∃ c : ℝ, 0 < c ∧ LongDivisorEstimate K c ∧ GoldbachLongInput K c) := by
  have ho : p ≠ 2 := by obtain ⟨k,hk⟩ := hf.2.1; omega
  have hodd : ringChar K ≠ 2 := by
    rw [CharP.ringChar_of_prime_eq_zero hf.1 (CharP.cast_eq_zero K p)]
    exact ho
  have H := interval_betti_from_chowla K hodd
  obtain ⟨δ,C,d₀,hδ,hC,h⟩ := eventual_progression_of_external K
    (progression_of_interval_betti K p hf H)
  refine ⟨short_of_eventual_progression K δ C d₀ hδ hC h, long_inputs_of_averaged K p hf ?_⟩
  exact averaged_of_primitive_expansion K p hf (by linarith [Real.sqrt_nonneg (Nat.card K)])
    (primitive_of_interval_betti K hodd H) (split_expansion_proved K p hf.1 ho)

theorem prime_witnesses_from_chowla (p : ℕ) [CharP K p] (hf : FieldSizeHypothesis K p) :
    UniformPrimeWitnesses K := by
  have hp : 3 ≤ p := by
    have := hf.1.two_le
    obtain ⟨k,hk⟩ := hf.2.1
    omega
  have hq : 3 ≤ fieldSize K := by
    have h := reciprocal_threshold K p hf
    rw [Nat.card_eq_fintype_card] at h
    exact le_trans (by norm_num : (3 : ℝ) ≤ 128) h
  obtain ⟨_,ht,hg⟩ := twin_and_goldbach_from_chowla K p hf
  exact witnesses_of_asymptotics K hq (odd_field_two_ne_zero K p hp) ht hg

#print axioms short_and_long_from_chowla
#print axioms prime_witnesses_from_chowla
#print axioms interval_betti_from_chowla
#print axioms twin_and_goldbach_from_chowla
end TwinGoldFqt
