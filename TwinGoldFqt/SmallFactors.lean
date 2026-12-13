import TwinGoldFqt.SquareCongruence

/-! Uniform subexponential factors in Sections 1 and 5.
The constants below are independent of the polynomial and its degree. -/
namespace TwinGoldFqt

noncomputable section

variable (K : Type*) [Field K] [Fintype K]

def smallMonics (L : ℕ) : Finset (Polynomial K) := by
  classical
  exact (Finset.range L).biUnion (monics K)

theorem smallMonics_card_le (L : ℕ) :
    (smallMonics K L).card ≤ (Finset.range L).sum (fun j => Fintype.card K ^ j) := by
  classical
  unfold smallMonics
  calc
    _ ≤ (Finset.range L).sum (fun j => (monics K j).card) :=
      Finset.card_biUnion_le
    _ = _ := by simp only [monics_card]

/-- Count large prime divisors by their total degree. -/
theorem prime_count_cutoff (g : Polynomial K) (hg : g ≠ 0) (L : ℕ) :
    L * (primeDivisors K g).card ≤
      L * (smallMonics K L).card + g.natDegree := by
  classical
  let s := primeDivisors K g
  let a := s.filter (fun P => P.natDegree < L)
  let b := s.filter (fun P => ¬ P.natDegree < L)
  have hsplit : a.card + b.card = s.card :=
    Finset.filter_card_add_filter_neg_card_eq_card (s := s) (fun P => P.natDegree < L)
  have has : a ⊆ smallMonics K L := by
    intro P hP
    have hh := Finset.mem_filter.mp hP
    have hp := primeDivisor_properties K g P hh.1
    unfold smallMonics
    exact Finset.mem_biUnion.mpr ⟨P.natDegree, Finset.mem_range.mpr hh.2,
      (mem_monics_iff K _ _).mpr ⟨hp.1, rfl⟩⟩
  have hlarge : L * b.card ≤ g.natDegree := by
    calc
      _ = b.sum (fun _ => L) := by simp [nsmul_eq_mul, mul_comm]
      _ ≤ b.sum (fun P => P.natDegree) := by
        apply Finset.sum_le_sum
        intro P hP
        exact le_of_not_gt (Finset.mem_filter.mp hP).2
      _ ≤ _ := distinct_divisor_degree_bound K b g hg (fun P hP =>
        primeDivisor_properties K g P (Finset.mem_filter.mp hP).1)
  change L * s.card ≤ _
  rw [← hsplit, Nat.mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_left L (Finset.card_le_card has)) hlarge

/-- Explicit uniform epsilon bound for 2^omega(g).  This is the
subexponential factor used both in the Euler tail and in counting
the exceptional squarefree part and the sign classes on p. 6. -/
theorem two_pow_prime_count_uniform (eta : ℝ) (heta : 0 < eta)
    (hq : 2 ≤ fieldSize K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (g : Polynomial K),
      g ≠ 0 → g.natDegree ≤ 2*n →
        (2 : ℝ) ^ (primeDivisors K g).card ≤ C * qpow (fieldSize K) (eta * (n : ℝ)) := by
  obtain ⟨L, hL⟩ := exists_nat_gt (2 / eta)
  have hL0 : 0 < (L : ℝ) := lt_trans (by positivity : 0 < 2 / eta) hL
  have hLeta : 2 ≤ eta * (L : ℝ) := by
    have hh := (div_lt_iff₀ heta).mp hL
    linarith
  let S := (smallMonics K L).card
  let q := fieldSize K
  have hq0 : 0 < q := by dsimp [q]; linarith
  have hq1 : 1 ≤ q := by dsimp [q]; linarith
  refine ⟨q ^ S, pow_nonneg hq0.le _, ?_⟩
  intro n g hg hd
  let w := (primeDivisors K g).card
  have hcount : (L : ℝ) * (w : ℝ) ≤ (L : ℝ) * (S : ℝ) + 2 * (n : ℝ) := by
    have hn : L * w ≤ L * S + 2*n :=
      (prime_count_cutoff K g hg L).trans (Nat.add_le_add_left hd _)
    exact_mod_cast hn
  have hle : (w : ℝ) ≤ (S : ℝ) + eta * (n : ℝ) := by
    apply le_of_mul_le_mul_left _ hL0
    have hm := mul_le_mul_of_nonneg_right hLeta (show 0 ≤ (n : ℝ) by positivity)
    linarith only [hcount, hm]
  calc
    _ ≤ q ^ w := pow_le_pow_left₀ (by norm_num) hq _
    _ = qpow q (w : ℝ) := (qpow_nat q w).symm
    _ ≤ qpow q ((S : ℝ) + eta * (n : ℝ)) := qpow_mono q hq1 hle
    _ = _ := by rw [qpow_add q _ _ hq0, qpow_nat q S]

/-- Two independently counted choices can share one prescribed
subexponential allowance by applying the theorem at half the rate. -/
theorem two_prime_counts_uniform (eta : ℝ) (heta : 0 < eta)
    (hq : 2 ≤ fieldSize K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (g h : Polynomial K),
      g ≠ 0 → h ≠ 0 → g.natDegree ≤ 2*n → h.natDegree ≤ 2*n →
      (2 : ℝ) ^ (primeDivisors K g).card * 2 ^ (primeDivisors K h).card ≤
        C * qpow (fieldSize K) (eta * (n : ℝ)) := by
  obtain ⟨A, hA, ha⟩ := two_pow_prime_count_uniform K (eta/2) (by linarith) hq
  have hq0 : 0 < fieldSize K := by linarith
  refine ⟨A*A, mul_nonneg hA hA, ?_⟩
  intro n g h hg hh hdg hdh
  calc
    _ ≤ (A*qpow (fieldSize K) (eta/2*(n : ℝ))) *
        (A*qpow (fieldSize K) (eta/2*(n : ℝ))) :=
      mul_le_mul (ha n g hg hdg) (ha n h hh hdh) (by positivity)
        (mul_nonneg hA (qpow_nonneg _ _ hq0.le))
    _ = A*A*(qpow (fieldSize K) (eta/2*(n : ℝ)) *
        qpow (fieldSize K) (eta/2*(n : ℝ))) := by ring
    _ = _ := by rw [← qpow_add _ _ _ hq0]; congr 1 <;> ring

#print axioms smallMonics_card_le
#print axioms prime_count_cutoff
#print axioms two_pow_prime_count_uniform
#print axioms two_prime_counts_uniform

end
end TwinGoldFqt
