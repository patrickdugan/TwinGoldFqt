import TwinGoldFqt.GoldbachAssembly

/-! The last assertion on page 6 needs a positive lower bound uniform
in the target. Pass from finite product comparisons to the actual limit. -/
namespace TwinGoldFqt
noncomputable section
variable (K : Type*) [Field K] [Fintype K]

theorem singularSeries_uniform_lower (hq : 3 ≤ fieldSize K) :
    0 < singularSeries K 1 ∧ ∀ h : Polynomial K, h ≠ 0 →
      singularSeries K 1 ≤ singularSeries K h := by
  classical
  obtain ⟨hprod,hpos⟩ := singularSeries_convergent_pos K 1 one_ne_zero hq
  refine ⟨hpos,?_⟩
  intro h hh
  apply le_of_tendsto_of_tendsto' hprod (singularSeries_convergent_pos K h hh hq).1
  intro s
  apply Finset.prod_le_prod₀ (fun P _ => (singularFactor_pos K 1 P hq).le)
  intro P _
  unfold singularFactor
  by_cases hp : P.Monic ∧ Irreducible P
  · have hnot : ¬ P ∣ 1 := fun hd => hp.2.not_isUnit (isUnit_of_dvd_one hd)
    rw [if_pos hp,if_pos hp,if_neg hnot]
    split_ifs
    · have hN := hq.trans (primeNorm_ge_q K P hp.2)
      have hN0 : 0 < primeNorm K P := by linarith
      have hlt : 1 / primeNorm K P < 1 := (div_lt_iff₀ hN0).mpr (by linarith)
      apply le_trans (sub_le_self _ (by positivity : 0 ≤ 1 / (primeNorm K P - 1)^2))
      apply (le_div_iff₀ (by linarith : 0 < 1 - 1 / primeNorm K P)).mpr
      linarith [one_div_pos.mpr hN0]
    · exact le_rfl
  · rw [if_neg hp,if_neg hp]

/-- The threshold N is independent of the shift or the Goldbach target. -/
theorem uniform_count_positive (hq : 3 ≤ fieldSize K) (c A : ℝ) (hc : 0 < c) (hA : 0 ≤ A) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (h : Polynomial K) (count : ℝ), h ≠ 0 →
      |count - mainTerm K n h / (n : ℝ)^2| ≤ A * rate K c n / (n : ℝ)^2 →
      0 < count := by
  obtain ⟨hpos,hmin⟩ := singularSeries_uniform_lower K hq
  obtain ⟨B,_,hB⟩ := polynomial_absorption (fieldSize K) 0 c (fieldSize_gt_one K) hc 1
  obtain ⟨N,hN⟩ := exists_nat_gt (A*B/singularSeries K 1)
  refine ⟨N+1,?_⟩
  intro n hn h count hh he
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hq' : 0 < fieldSize K := by linarith
  have hAB : A*B < (n : ℝ)*singularSeries K 1 := by
    apply (div_lt_iff₀ hpos).mp
    exact hN.trans_le (by exact_mod_cast (by omega : N ≤ n))
  have hb : (n : ℝ) * rate K c n ≤ B * fieldSize K ^ n := by
    rw [← Real.rpow_natCast]
    simpa only [rate,pow_one,sub_zero,one_mul] using! hB n
  have hlt : A * rate K c n < mainTerm K n h := by
    apply lt_of_mul_lt_mul_left _ hn'.le
    calc
      _ = A * ((n : ℝ) * rate K c n) := by ring
      _ ≤ A * (B * fieldSize K ^ n) := mul_le_mul_of_nonneg_left hb hA
      _ = A*B * fieldSize K ^ n := by ring
      _ < (n : ℝ)*singularSeries K 1 * fieldSize K ^ n :=
        mul_lt_mul_of_pos_right hAB (pow_pos hq' n)
      _ ≤ (n : ℝ)*singularSeries K h * fieldSize K ^ n :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hmin h hh) hn'.le) (by positivity)
      _ = _ := by unfold mainTerm; ring
  have := div_lt_div_of_pos_right hlt (by positivity : 0 < (n : ℝ)^2)
  linarith [(abs_le.mp he).1]

theorem twin_count_eventually_positive (hq : 3 ≤ fieldSize K)
    (c : ℝ) (hc : 0 < c) (H : PrimePairAsymptotic K c) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ h, admissible K n h → 0 < pairCount K n h := by
  obtain ⟨A,hA,he⟩ := H
  obtain ⟨N,hN⟩ := uniform_count_positive K hq c A hc hA
  exact ⟨N,fun n hn h hh => hN n hn h _ hh.1 (he n h hh)⟩

theorem goldbach_count_eventually_positive (hq : 3 ≤ fieldSize K) (h2 : (2 : K) ≠ 0)
    (c : ℝ) (hc : 0 < c) (H : GoldbachAsymptotic K c) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ h ∈ residues K n, 0 < goldbachCount K n h := by
  obtain ⟨A,hA,he⟩ := H
  obtain ⟨N,hN⟩ := uniform_count_positive K hq c A hc hA
  refine ⟨N+1,?_⟩
  intro n hn h hh
  exact hN n (by omega) (goldbachTarget K n h) _
    (goldbach_target_properties K n h hh h2).1 (he n h (by omega) hh)

#print axioms singularSeries_uniform_lower
#print axioms uniform_count_positive
#print axioms twin_count_eventually_positive
#print axioms goldbach_count_eventually_positive
end
end TwinGoldFqt
