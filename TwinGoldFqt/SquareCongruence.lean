import TwinGoldFqt.DerivativeFibers

/-! The local squarefree-part congruence from p. 6.
This proof uses prime divisibility, not a valuation with an artificial
value at zero. It handles zero factors automatically. -/
namespace TwinGoldFqt

section

variable {R : Type*} [CommRing R] [IsDomain R]

/-- Distribute a prime-power divisor of a product between its two factors. -/
theorem split_prime_power (P : R) (hP : Prime P) (k : ℕ) :
    ∀ x y : R, P ^ k ∣ x * y →
      ∃ i j : ℕ, i + j = k ∧ P ^ i ∣ x ∧ P ^ j ∣ y := by
  induction k with
  | zero =>
    intro x y _
    exact ⟨0, 0, rfl, by simp, by simp⟩
  | succ k ih =>
    intro x y h
    have hd : P ∣ x * y := by
      apply dvd_trans _ h
      rw [pow_succ']
      exact dvd_mul_right _ _
    rcases hP.dvd_mul.mp hd with hx | hy
    · obtain ⟨z, rfl⟩ := hx
      have h' : P ^ k ∣ z * y := by
        apply (mul_dvd_mul_iff_left hP.ne_zero).mp
        simpa only [← pow_succ', mul_assoc] using h
      obtain ⟨i, j, hij, hi, hj⟩ := ih z y h'
      refine ⟨i + 1, j, by omega, ?_, hj⟩
      rw [pow_succ']
      exact mul_dvd_mul_left _ hi
    · obtain ⟨z, rfl⟩ := hy
      have h' : P ^ k ∣ x * z := by
        apply (mul_dvd_mul_iff_left hP.ne_zero).mp
        rw [show P * (x * z) = x * (P * z) by ring]
        simpa only [← pow_succ'] using h
      obtain ⟨i, j, hij, hi, hj⟩ := ih x z h'
      refine ⟨i, j + 1, by omega, hi, ?_⟩
      rw [pow_succ']
      exact mul_dvd_mul_left _ hj

theorem prime_power_sign (P : R) (hP : Prime P) (b : ℕ) (hb : 0 < b)
    (Y Y0 : R) (h : P ^ (2*b-1) ∣ (Y-Y0)*(Y+Y0)) :
    P ^ b ∣ Y-Y0 ∨ P ^ b ∣ Y+Y0 := by
  obtain ⟨i, j, hij, hi, hj⟩ := split_prime_power P hP (2*b-1) _ _ h
  by_cases hbi : b ≤ i
  · exact Or.inl (dvd_trans (pow_dvd_pow P hbi) hi)
  · have hbj : b ≤ j := by omega
    exact Or.inr (dvd_trans (pow_dvd_pow P hbj) hj)

/-- If the prefactor is squarefree at P, the quadratic congruence
modulo P^(2b) permits only the two sign classes modulo P^b.
No nonzero assumption on Y or Y0 is necessary. -/
theorem square_congruence_sign (P A Y Y0 : R) (hP : Prime P)
    (hA : ¬ P ^ 2 ∣ A) (b : ℕ) (hb : 0 < b)
    (h : P ^ (2*b) ∣ A * (Y^2-Y0^2)) :
    P ^ b ∣ Y-Y0 ∨ P ^ b ∣ Y+Y0 := by
  obtain ⟨i, j, hij, hi, hj⟩ := split_prime_power P hP (2*b) A (Y^2-Y0^2) h
  have hi1 : i ≤ 1 := by
    by_contra! hh
    exact hA (dvd_trans (pow_dvd_pow P (show 2 ≤ i by omega)) hi)
  have hj' : P ^ (2*b-1) ∣ Y^2-Y0^2 :=
    dvd_trans (pow_dvd_pow P (show 2*b-1 ≤ j by omega)) hj
  apply prime_power_sign P hP b hb Y Y0
  convert hj' using 1 <;> ring

#print axioms split_prime_power
#print axioms prime_power_sign
#print axioms square_congruence_sign

end
end TwinGoldFqt
