import TwinGoldFqt.Arithmetic

/-! Coefficient-level checks of the concrete polynomial definitions.
No geometric input is needed for these statements. -/

namespace TwinGoldFqt

noncomputable section

variable (K : Type*) [Field K] [Fintype K]

theorem lowPoly_coeff (n : ℕ) (a : Fin n → K) (i : Fin n) :
    (lowPoly K n a).coeff (i : ℕ) = a i := by
  classical
  unfold lowPoly
  rw [Polynomial.finset_sum_coeff, Finset.sum_eq_single i]
  · simp [Polynomial.coeff_C_mul_X_pow]
  · intro j hj hji
    have hval : (i : ℕ) ≠ (j : ℕ) := fun h => hji (Fin.ext h.symm)
    simp [Polynomial.coeff_C_mul_X_pow, hval]
  · simp

theorem lowPoly_coeff_ge (n : ℕ) (a : Fin n → K) (k : ℕ) (hk : n ≤ k) :
    (lowPoly K n a).coeff k = 0 := by
  classical
  unfold lowPoly
  rw [Polynomial.finset_sum_coeff]
  apply Finset.sum_eq_zero
  intro i hi
  have hne : k ≠ (i : ℕ) := by omega
  simp [Polynomial.coeff_C_mul_X_pow, hne]

theorem lowPoly_injective (n : ℕ) : Function.Injective (lowPoly K n) := by
  intro a b h
  funext i
  have hc := congrArg (fun f : Polynomial K => f.coeff (i : ℕ)) h
  simpa only [lowPoly_coeff] using hc

theorem mem_residues_iff (n : ℕ) (f : Polynomial K) :
    f ∈ residues K n ↔ ∀ k : ℕ, n ≤ k → f.coeff k = 0 := by
  classical
  unfold residues
  rw [Finset.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact lowPoly_coeff_ge K n a
  · intro h
    refine ⟨fun i => f.coeff (i : ℕ), Finset.mem_univ _, ?_⟩
    apply Polynomial.ext
    intro k
    by_cases hk : k < n
    · exact lowPoly_coeff K n (fun i => f.coeff (i : ℕ)) ⟨k, hk⟩
    · rw [lowPoly_coeff_ge K n _ k (le_of_not_gt hk), h k (le_of_not_gt hk)]

theorem residues_card (n : ℕ) : (residues K n).card = Fintype.card K ^ n := by
  classical
  unfold residues
  rw [Finset.card_image_of_injective _ (lowPoly_injective K n), Finset.card_univ,
    Fintype.card_pi_const]

theorem monics_card (n : ℕ) : (monics K n).card = Fintype.card K ^ n := by
  classical
  unfold monics
  rw [Finset.card_image_of_injective]
  · exact residues_card K n
  · intro a b h
    exact add_left_cancel h

theorem mem_monics_iff (n : ℕ) (f : Polynomial K) :
    f ∈ monics K n ↔ f.Monic ∧ f.natDegree = n := by
  classical
  unfold monics
  rw [Finset.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    have hz := (mem_residues_iff K n a).mp ha
    have hcoeff : (Polynomial.X ^ n + a).coeff n = 1 := by
      rw [Polynomial.coeff_add, Polynomial.coeff_X_pow_self, hz n le_rfl, add_zero]
    have hle : (Polynomial.X ^ n + a).natDegree ≤ n := by
      apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
      intro k hk
      rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, hz k hk.le]
      simp [ne_of_gt hk]
    have hdeg := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hle
      (by rw [hcoeff]; exact one_ne_zero)
    refine ⟨?_, hdeg⟩
    unfold Polynomial.Monic
    rw [← Polynomial.coeff_natDegree, hdeg, hcoeff]
  · rintro ⟨hf, hdeg⟩
    refine ⟨f - Polynomial.X ^ n, ?_, by ring⟩
    apply (mem_residues_iff K n _).mpr
    intro k hk
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow]
    rcases eq_or_lt_of_le hk with he | hlt
    · subst k
      have hc := hf.coeff_natDegree
      rw [hdeg] at hc
      simp [hc]
    · have hc : f.coeff k = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hdeg]; exact hlt)
      simp [hc, ne_of_gt hlt]

theorem mobius_abs_le_one (f : Polynomial K) : |mobius K f| ≤ 1 := by
  classical
  unfold mobius
  split_ifs
  · simp [abs_pow]
  · simp

#print axioms lowPoly_coeff
#print axioms mem_residues_iff
#print axioms residues_card
#print axioms monics_card
#print axioms mem_monics_iff
#print axioms mobius_abs_le_one

end

end TwinGoldFqt
