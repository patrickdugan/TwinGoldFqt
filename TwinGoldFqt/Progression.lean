import TwinGoldFqt.Correspondence

/-! Page 3: make the two trace-formula interfaces independently auditable.
This proves the algebraic transfer, including grouping equal eigenvalues,
the binomial dimension estimate, and the mean over unit classes. -/

namespace TwinGoldFqt

noncomputable section

theorem choose_le_two_pow (N k : ℕ) : N.choose k ≤ 2 ^ N := by
  by_cases h : k ≤ N
  · rw [← Nat.sum_range_choose]
    exact Finset.single_le_sum (fun i hi => Nat.zero_le (N.choose i))
      (Finset.mem_range.mpr (by omega))
  · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge h)]
    exact Nat.zero_le _

theorem unit_group_betti_bound (D n : ℕ) :
    2 ^ (2 * n) * Nat.choose (D + 3 * n + 1) (2 * n + 1) ≤
      2 ^ (D + 5 * n + 1) := by
  calc
    _ ≤ 2 ^ (2 * n) * 2 ^ (D + 3 * n + 1) :=
      Nat.mul_le_mul_left _ (choose_le_two_pow _ _)
    _ = _ := by rw [← pow_add]; congr 1 <;> omega

/-- Group eigenvalues in the unit-group trace expansion. -/
def groupCoeff {ι : Type*} (s : Finset ι) (a c : ι → ℂ) (z : ℂ) : ℂ :=
  (s.filter (fun i => a i = z)).sum c

theorem grouped_mass_le {ι : Type*} (s : Finset ι) (a c : ι → ℂ) :
    (s.image a).sum (fun z => ‖groupCoeff s a c z‖) ≤ s.sum (fun i => ‖c i‖) := by
  classical
  calc
    _ ≤ (s.image a).sum (fun z => (s.filter (fun i => a i = z)).sum
          (fun i => ‖c i‖)) := by
      apply Finset.sum_le_sum
      intro z hz
      exact norm_sum_le _ _
    _ = _ := by
      simp only [Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_eq_single (a i)]
      · simp
      · intro z hz hne
        simp [Ne.symm hne]
      · intro h
        exact (h (Finset.mem_image.mpr ⟨i, hi, rfl⟩)).elim

theorem grouped_expSum {ι : Type*} (s : Finset ι) (a c : ι → ℂ) (k : ℕ) :
    expSum (s.image a) (groupCoeff s a c) k =
      s.sum (fun i => c i * a i ^ k) := by
  classical
  unfold expSum groupCoeff
  simp_rw [Finset.sum_mul, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_eq_single (a i)]
  · simp
  · intro z hz hne
    simp [Ne.symm hne]
  · intro h
    exact (h (Finset.mem_image.mpr ⟨i, hi, rfl⟩)).elim

/-- The root cover supplies a growth constant C, possibly depending on
n,g,a,b. The unit-group expansion supplies a uniform mass bound M.
The result removes C entirely. No simplicity of eigenvalues is assumed. -/
theorem two_trace_bound {ι : Type*} (s : Finset ι) (a c : ι → ℂ)
    (f : ℕ → ℂ) (R C M : ℝ) (hR : 0 < R) (hC : 0 ≤ C)
    (hroot : ∀ k : ℕ, 0 < k → ‖f k‖ ≤ C * R ^ k)
    (hunit : ∀ k : ℕ, 0 < k → f k = s.sum (fun i => c i * a i ^ k))
    (hmass : s.sum (fun i => ‖c i‖) ≤ M) :
    ‖f 1‖ ≤ M * R := by
  classical
  have hg : Growth (expSum (s.image a) (groupCoeff s a c)) R := by
    apply growth_from_positive _ R hR C hC
    intro k hk
    rw [grouped_expSum, ← hunit k hk]
    exact hroot k hk
  calc
    ‖f 1‖ = ‖expSum (s.image a) (groupCoeff s a c) 1‖ := by
      rw [grouped_expSum, ← hunit 1 (by decide)]
    _ ≤ ((s.image a).sum (fun z => ‖groupCoeff s a c z‖)) * R :=
      first_moment_bound _ _ _ hR hg
    _ ≤ M * R := mul_le_mul_of_nonneg_right ((grouped_mass_le s a c).trans hmass) hR.le

/-- Exact pairwise estimate from the two trace inputs of Proposition 1,
before absorbing polynomial factors. The index set can index the
eigenvalues with multiplicity over all relevant degrees and both fibers. -/
theorem progression_pair_bound {ι : Type*} (s : Finset ι) (a c : ι → ℂ)
    (f : ℕ → ℂ) (q C : ℝ) (D n : ℕ) (hq : 0 < q) (hC : 0 ≤ C)
    (hroot : ∀ k : ℕ, 0 < k →
      ‖f k‖ ≤ C * (Real.rpow q (((D : ℝ) + 1) / 2)) ^ k)
    (hunit : ∀ k : ℕ, 0 < k → f k = s.sum (fun i => c i * a i ^ k))
    (hcard : (s.card : ℝ) ≤ (2 : ℝ) ^ (D + 5 * n + 2))
    (hcoeff : ∀ i ∈ s, ‖c i‖ ≤ (n : ℝ)) :
    ‖f 1‖ ≤ (n : ℝ) * 2 ^ (D + 5 * n + 2) *
      Real.rpow q (((D : ℝ) + 1) / 2) := by
  apply two_trace_bound s a c f _ C _ (Real.rpow_pos_of_pos hq _) hC hroot hunit
  calc
    _ ≤ s.sum (fun _ => (n : ℝ)) := Finset.sum_le_sum hcoeff
    _ = (s.card : ℝ) * (n : ℝ) := by simp [nsmul_eq_mul]
    _ ≤ (n : ℝ) * 2 ^ (D + 5 * n + 2) := by
      rw [mul_comm (n : ℝ)]
      exact mul_le_mul_of_nonneg_right hcard (by positivity)

/-- Transfer pairwise control to the mean over the unit residue classes,
with an explicit nonnegative mass of missing prime powers E. -/
theorem mean_from_pairwise {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (a Q E M : ℝ) (f : ι → ℝ)
    (hpair : ∀ b ∈ s, |a - f b| ≤ M)
    (hmean : s.sum f = Q - E) (he : 0 ≤ E) :
    |a - Q / (s.card : ℝ)| ≤ M + E / (s.card : ℝ) := by
  classical
  have hd : 0 < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
  have hsum : |s.sum (fun b => a - f b)| ≤ (s.card : ℝ) * M := by
    calc
      _ ≤ s.sum (fun b => |a - f b|) := by
        simpa only [Real.norm_eq_abs] using norm_sum_le s (fun b => a - f b)
      _ ≤ s.sum (fun _ => M) := Finset.sum_le_sum hpair
      _ = _ := by simp [nsmul_eq_mul]
  have hident : s.sum (fun b => a - f b) =
      (s.card : ℝ) * (a - (Q - E) / (s.card : ℝ)) := by
    rw [Finset.sum_sub_distrib, hmean]
    simp only [Finset.sum_const, nsmul_eq_mul]
    field_simp <;> ring
  rw [hident, abs_mul, abs_of_pos hd] at hsum
  have hm : |a - (Q - E) / (s.card : ℝ)| ≤ M :=
    le_of_mul_le_mul_left hsum hd
  calc
    _ = |(a - (Q - E) / (s.card : ℝ)) - E / (s.card : ℝ)| := by
      congr 1 <;> ring
    _ ≤ |a - (Q - E) / (s.card : ℝ)| + |E / (s.card : ℝ)| := by
      simpa only [Real.norm_eq_abs] using norm_sub_le
        (a - (Q - E) / (s.card : ℝ)) (E / (s.card : ℝ))
    _ ≤ _ := by rw [abs_of_nonneg (div_nonneg he hd.le)]; exact add_le_add_right hm _

#print axioms unit_group_betti_bound
#print axioms grouped_mass_le
#print axioms grouped_expSum
#print axioms two_trace_bound
#print axioms progression_pair_bound
#print axioms mean_from_pairwise

end

end TwinGoldFqt
