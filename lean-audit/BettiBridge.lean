import TwinGoldFqt.ExternalBridge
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

#print axioms interval_betti_from_chowla
#print axioms twin_and_goldbach_from_chowla
end TwinGoldFqt
