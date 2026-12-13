import TwinGoldFqt.Arithmetic

/-! Uniform polynomial-factor absorption for the exponents in Section 1.
The output constant depends only on q, the two exponents and k. -/

namespace TwinGoldFqt

noncomputable section

theorem polynomial_absorption (q c d : ℝ) (hq : 1 < q) (hcd : c < d) (k : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ,
      (n : ℝ) ^ k * Real.rpow q ((1 - d) * (n : ℝ)) ≤
        A * Real.rpow q ((1 - c) * (n : ℝ)) := by
  have hq0 : 0 < q := by linarith
  have hgap : 0 < Real.log q * (d - c) :=
    mul_pos (Real.log_pos hq) (sub_pos.mpr hcd)
  let e := Real.log q * (d - c) / ((k : ℝ) + 1)
  have he : 0 < e := by dsimp [e]; positivity
  have hek : (k : ℝ) * e ≤ Real.log q * (d - c) := by
    change (k : ℝ) * (Real.log q * (d - c) / ((k : ℝ) + 1)) ≤ _
    calc
      _ = ((k : ℝ) * (Real.log q * (d - c))) / ((k : ℝ) + 1) := by ring
      _ ≤ _ := (div_le_iff₀ (by positivity : 0 < (k : ℝ) + 1)).2 (by
        nlinarith only [hgap])
  refine ⟨(1 / e) ^ k, by positivity, ?_⟩
  intro n
  have hn : (n : ℝ) ≤ Real.exp (e * (n : ℝ)) / e := by
    apply (le_div_iff₀ he).mpr
    linarith [Real.add_one_le_exp (e * (n : ℝ))]
  have hpow : (n : ℝ) ^ k ≤ (Real.exp (e * (n : ℝ)) / e) ^ k :=
    pow_le_pow_left₀ (by positivity) hn _
  have hexp : (k : ℝ) * (e * (n : ℝ)) + Real.log q * ((1 - d) * (n : ℝ))
      ≤ Real.log q * ((1 - c) * (n : ℝ)) := by
    have hh := mul_le_mul_of_nonneg_right hek (by positivity : 0 ≤ (n : ℝ))
    linarith only [hh]
  calc
    _ ≤ (Real.exp (e * (n : ℝ)) / e) ^ k * Real.rpow q ((1 - d) * (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hq0.le _)
    _ = (1 / e) ^ k * Real.exp ((k : ℝ) * (e * (n : ℝ)) +
        Real.log q * ((1 - d) * (n : ℝ))) := by
      have hdexp : Real.rpow q ((1 - d) * (n : ℝ)) =
          Real.exp (Real.log q * ((1 - d) * (n : ℝ))) :=
        Real.rpow_def_of_pos hq0 _
      have heinv : (1 / e) ^ k = 1 / e ^ k := by
        simpa only [one_pow] using (div_pow (1 : ℝ) e k)
      rw [div_pow, ← Real.exp_nat_mul, hdexp, Real.exp_add, heinv]
      ring
    _ ≤ _ := by
      have hcexp : Real.rpow q ((1 - c) * (n : ℝ)) =
          Real.exp (Real.log q * ((1 - c) * (n : ℝ))) :=
        Real.rpow_def_of_pos hq0 _
      rw [hcexp]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity)

variable (K : Type*) [Field K] [Fintype K]

theorem long_uniform_of_estimate (c c1 : ℝ) (hq : 1 < fieldSize K)
    (hc : c < c1) (h : LongDivisorEstimate K c1) :
    UniformBound K (longPart K) c := by
  obtain ⟨A, hA, ha⟩ := h
  obtain ⟨B, hB, hb⟩ := polynomial_absorption (fieldSize K) c c1 hq hc 4
  refine ⟨A * B, mul_nonneg hA hB, ?_⟩
  intro n h hh
  calc
    _ ≤ A * ((n : ℝ) ^ 4 * rate K c1 n) := by simpa only [mul_assoc] using ha n h hh
    _ ≤ A * (B * rate K c n) := mul_le_mul_of_nonneg_left (hb n) hA
    _ = _ := by ring

/-- Exact unweighted conclusion, with the paper's n^-2 error factor.
Admissibility guarantees n > 0. -/
def PrimePairAsymptotic (c : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n h, admissible K n h →
    |pairCount K n h - mainTerm K n h / (n : ℝ) ^ 2| ≤
      C * rate K c n / (n : ℝ) ^ 2

theorem unweight_pair_count (c : ℝ)
    (h : UniformBound K (fun n h => (n : ℝ) ^ 2 * pairCount K n h - mainTerm K n h) c) :
    PrimePairAsymptotic K c := by
  obtain ⟨C, hC, hc⟩ := h
  refine ⟨C, hC, ?_⟩
  intro n h hh
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hh.2
  have hn2 : 0 < (n : ℝ) ^ 2 := by
    have : 0 < (n : ℝ) := by exact_mod_cast hn
    positivity
  calc
    _ = |((n : ℝ) ^ 2 * pairCount K n h - mainTerm K n h) / (n : ℝ) ^ 2| := by
      congr 1
      field_simp <;> ring
    _ = |(n : ℝ) ^ 2 * pairCount K n h - mainTerm K n h| / (n : ℝ) ^ 2 := by
      rw [abs_div, abs_of_pos hn2]
    _ ≤ _ := div_le_div_of_nonneg_right (hc n h hh) hn2.le

#print axioms polynomial_absorption
#print axioms long_uniform_of_estimate
#print axioms unweight_pair_count

end

end TwinGoldFqt
