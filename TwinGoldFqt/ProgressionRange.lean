import TwinGoldFqt.MeanTail

/-! Numerical interface to the progression theorem in LeanEval-solutions
88fe48fb. These are comparisons of hypotheses only. -/
namespace TwinGoldFqt
noncomputable section
variable (K : Type*) [Field K] [Fintype K]

theorem progression_external_range (n m : ℕ) (hm : m ≤ cutoff n) :
    (1 - 1/50 : ℝ) * (m : ℝ) ≤ ((n-m : ℕ) : ℝ) := by
  unfold cutoff at hm
  have h : 49*m ≤ 50*(n-m) := by omega
  have h' : 49*(m : ℝ) ≤ 50*((n-m : ℕ) : ℝ) := by exact_mod_cast h
  linarith

theorem progression_external_threshold (p : ℕ) (hf : FieldSizeHypothesis K p) :
    (0 : ℝ) < 1/50 ∧ (1/50 : ℝ) < 1/32 ∧
    (p : ℝ)^2*(Real.exp 1)^2*(1+50/(1-32*(1/50)))^2 < fieldSize K := by
  refine ⟨by norm_num,by norm_num,lt_of_le_of_lt ?_ hf.2.2⟩
  rw [mul_pow,mul_pow]
  have h : (1+50/(1-32*(1/50)) : ℝ)^2 ≤ 600^2 := by norm_num
  calc
    _ ≤ (p : ℝ)^2*(Real.exp 1)^2*600^2 := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

/-- Reduce arbitrary residue representatives to the external degree range,
even when the original representative has degree greater than n. -/
theorem progression_external_representative (n : ℕ) (g a : Polynomial K)
    (hg : g.Monic) (hm : g.natDegree ≤ cutoff n) (hc : IsCoprime a g) :
    ∃ b : Polynomial K, b.degree < (↑n : WithBot ℕ) ∧ IsCoprime b g ∧
      progression K n g a = progression K n g b := by
  classical
  let b := a %ₘ g
  have hd : g ∣ a-b := remainder_congr K g a hg
  have hmn : g.natDegree ≤ n := by unfold cutoff at hm; omega
  refine ⟨b,?_,(coprime_congr K a b g hd).mp hc,?_⟩
  · have h := Polynomial.degree_modByMonic_lt a hg
    rw [Polynomial.degree_eq_natDegree hg.ne_zero] at h
    exact lt_of_lt_of_le h (by exact_mod_cast hmn)
  · have he : (monics K n).filter (fun f => g ∣ f-a) =
        (monics K n).filter (fun f => g ∣ f-b) := by
      ext f
      simp only [Finset.mem_filter]
      refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
      · convert dvd_add h hd using 1
        ring
      · convert dvd_sub h hd using 1
        ring
    unfold progression
    rw [he]

#print axioms progression_external_range
#print axioms progression_external_threshold
#print axioms progression_external_representative
end
end TwinGoldFqt
