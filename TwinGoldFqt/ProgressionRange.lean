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

/-- Local transcription of the *conclusion* of the external estimate
at ω = 1/50. The external arithmetic and its proof are not imported. -/
def EventualProgressionEstimate (δ C : ℝ) (d₀ : ℕ) : Prop :=
  ∀ d ≥ d₀, ∀ M a : Polynomial K, M.Monic → Squarefree M → IsCoprime a M →
    a.degree < (↑(M.natDegree+d) : WithBot ℕ) →
    (1 - 1/50 : ℝ) * (M.natDegree : ℝ) ≤ (d : ℝ) →
    |(∑ g ∈ monics K d, vonMangoldt K (a+g*M)) -
      fieldSize K ^ (M.natDegree+d) / totient K M| ≤
        C * Real.rpow (fieldSize K) ((1-δ)*(d : ℝ))

/-- No loss of uniformity when removing d₀. Below the threshold,
n ≤ 3d₀ and both nonnegative quantities are at most q^n. -/
theorem short_of_eventual_progression (δ C : ℝ) (d₀ : ℕ)
    (hδ : 0 < δ) (hC : 0 ≤ C) (H : EventualProgressionEstimate K δ C d₀) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/4 ∧ ShortProgression K ε := by
  classical
  let ε := min δ (1/4)
  have hε : ε ≤ 1/4 := min_le_right _ _
  have hq := fieldSize_gt_one K
  have hq0 : 0 < fieldSize K := by linarith
  refine ⟨ε,lt_min hδ (by norm_num),hε,C+fieldSize K^(3*d₀),by positivity,?_⟩
  intro n g a hg hs hm hj hc
  let d := n-g.natDegree
  have hmn : g.natDegree ≤ n := by unfold cutoff at hj; omega
  have hn : 0 < n := by omega
  have hd : g.natDegree + d = n := Nat.add_sub_of_le hmn
  have hrate : 1 ≤ Real.rpow (fieldSize K) ((1-ε)*(d : ℝ)) :=
    Real.one_le_rpow hq.le (mul_nonneg (by linarith) (by positivity))
  by_cases ht : d₀ ≤ d
  · obtain ⟨b,hb,hcop,he⟩ := progression_external_representative K n g a hg hj hc
    have hb' : b.natDegree < n := by
      by_cases hz : b = 0
      · simpa [hz] using hn
      · rw [Polynomial.degree_eq_natDegree hz] at hb
        exact_mod_cast hb
    have he' : (∑ f ∈ monics K d, vonMangoldt K (b+f*g)) = progression K n g b := by
      simpa only [mul_comm g,d] using progression_reindex K n g.natDegree g b
        ((mem_monics_iff K _ _).mpr ⟨hg,rfl⟩) hmn hb'
    have hmain := H d ht g b hg hs hcop (by rw [hd]; exact hb)
      (progression_external_range n _ hj)
    rw [he',hd] at hmain
    rw [he]
    apply hmain.trans
    apply mul_le_mul (le_add_of_nonneg_right (by positivity)) _
      (Real.rpow_nonneg hq0.le _) (by positivity)
    exact Real.rpow_le_rpow_of_exponent_le hq.le
      (mul_le_mul_of_nonneg_right (sub_le_sub_left (min_le_left δ (1/4)) 1) (Nat.cast_nonneg d))
  · have hsmall : n ≤ 3*d₀ := by unfold cutoff at hj; dsimp [d] at ht; omega
    have hsum : progression K n g a ≤ fieldSize K ^ n := by
      rw [← total_vonMangoldt K n hn]
      unfold progression
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun f _ _ => vonMangoldt_nonneg K f)
    have hpos : 0 ≤ progression K n g a := by
      unfold progression
      exact Finset.sum_nonneg (fun f _ => vonMangoldt_nonneg K f)
    have hφ := totient_ge_one K g hm
    have hdiv := div_le_self (pow_nonneg hq0.le n) hφ
    have hnon := div_nonneg (pow_nonneg hq0.le n) (zero_le_one.trans hφ)
    calc
      _ ≤ fieldSize K ^ n := abs_le.mpr ⟨by linarith,by linarith⟩
      _ ≤ fieldSize K ^ (3*d₀) := pow_le_pow_right₀ hq.le hsmall
      _ ≤ C+fieldSize K ^ (3*d₀) := le_add_of_nonneg_left hC
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hrate

#print axioms short_of_eventual_progression
#print axioms progression_external_range
#print axioms progression_external_threshold
#print axioms progression_external_representative
end
end TwinGoldFqt
