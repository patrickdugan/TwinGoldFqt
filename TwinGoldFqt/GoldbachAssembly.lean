import TwinGoldFqt.GoldbachEuler

/-! Exact assembly and a conditional full Goldbach asymptotic.
The remaining long-divisor estimate is explicitly for slope minus one;
the twin-prime estimate is never silently substituted. -/
namespace TwinGoldFqt
noncomputable section
variable (K : Type*) [Field K] [Fintype K]

def goldbachLongPart (n : ℕ) (h : Polynomial K) : ℝ :=
  ((Finset.range (n+1)).filter (fun j => cutoff n < j)).sum
    (fun j => goldbachDivisorTerm K n j h)

theorem goldbach_coprime_split (n : ℕ) (h : Polynomial K) :
    goldbachCoprimeCorrelation K n h = goldbachShortPart K n h + goldbachLongPart K n h := by
  classical
  rw [goldbach_divisor_sum K n h]
  unfold goldbachShortPart goldbachLongPart
  have hcut : cutoff n ≤ n := by unfold cutoff; omega
  have he : (Finset.range (n+1)).filter (fun j => j ≤ cutoff n) =
      Finset.range (cutoff n+1) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_range]
    omega
  have hs := Finset.sum_filter_add_sum_filter_not (Finset.range (n+1))
    (fun j => j ≤ cutoff n) (fun j => goldbachDivisorTerm K n j h)
  rw [he] at hs
  simpa only [not_le] using hs.symm


def GoldbachUniformBound (E : ℕ → Polynomial K → ℝ) (c : ℝ) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ (n : ℕ) (h : Polynomial K),
    0 < n → h ∈ residues K n → |E n h| ≤ A*rate K c n

def GoldbachLongInput (c : ℝ) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ (n : ℕ) (h : Polynomial K),
    0 < n → h ∈ residues K n →
    |goldbachLongPart K n h| ≤ A*(n : ℝ)^4*rate K c n

def GoldbachAsymptotic (c : ℝ) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ (n : ℕ) (h : Polynomial K),
    0 < n → h ∈ residues K n →
    |goldbachCount K n h - mainTerm K n (goldbachTarget K n h)/(n : ℝ)^2| ≤
      A*rate K c n/(n : ℝ)^2

theorem goldbach_uniform_weaken (E : ℕ → Polynomial K → ℝ) (c d : ℝ)
    (hcd : c ≤ d) (H : GoldbachUniformBound K E d) :
    GoldbachUniformBound K E c := by
  obtain ⟨A,hA,hb⟩ := H
  refine ⟨A,hA,?_⟩
  intro n h hn hh
  apply (hb n h hn hh).trans
  apply mul_le_mul_of_nonneg_left _ hA
  apply qpow_mono (fieldSize K) (fieldSize_gt_one K).le
  nlinarith only [mul_le_mul_of_nonneg_right hcd (show 0 ≤ (n : ℝ) by positivity)]

theorem goldbach_uniform_add (c : ℝ) (E F : ℕ → Polynomial K → ℝ)
    (HE : GoldbachUniformBound K E c) (HF : GoldbachUniformBound K F c) :
    GoldbachUniformBound K (fun n h => E n h+F n h) c := by
  obtain ⟨A,hA,ha⟩ := HE
  obtain ⟨B,hB,hb⟩ := HF
  refine ⟨A+B,by positivity,?_⟩
  intro n h hn hh
  calc
    |E n h+F n h| ≤ |E n h|+|F n h| := abs_add_le _ _
    _ ≤ A*rate K c n+B*rate K c n := add_le_add (ha n h hn hh) (hb n h hn hh)
    _ = _ := by ring

theorem goldbach_long_uniform (c d : ℝ) (hc : c < d)
    (H : GoldbachLongInput K d) :
    GoldbachUniformBound K (goldbachLongPart K) c := by
  obtain ⟨A,hA,ha⟩ := H
  obtain ⟨B,hB,hb⟩ := polynomial_absorption (fieldSize K) c d
    (fieldSize_gt_one K) hc 4
  refine ⟨A*B,mul_nonneg hA hB,?_⟩
  intro n h hn hh
  calc
    _ ≤ A*((n : ℝ)^4*rate K d n) := by simpa only [mul_assoc] using ha n h hn hh
    _ ≤ A*(B*rate K c n) := mul_le_mul_of_nonneg_left (hb n) hA
    _ = _ := by ring

theorem goldbach_diagonal_uniform (c : ℝ) (hc : c < 1)
    (h2 : (2 : Polynomial K) ≠ 0) :
    GoldbachUniformBound K (fun n h =>
      goldbachCorrelation K n h-goldbachCoprimeCorrelation K n h) c := by
  obtain ⟨A,hA,ha⟩ := polynomial_absorption (fieldSize K) c 1
    (fieldSize_gt_one K) hc 2
  refine ⟨A,hA,?_⟩
  intro n h hn hh
  calc
    _ ≤ (n : ℝ)^2 := goldbach_coprime_error K n h hh h2
    _ ≤ A*rate K c n := by simpa [rate] using ha n

theorem goldbach_prime_power_uniform (c : ℝ) (hc : c < 1/2) :
    GoldbachUniformBound K (fun n h => (n : ℝ)^2*goldbachCount K n h-goldbachCorrelation K n h) c := by
  obtain ⟨A,hA,ha⟩ := polynomial_absorption (fieldSize K) c (1/2)
    (fieldSize_gt_one K) hc 4
  refine ⟨8*A,by positivity,?_⟩
  intro n h hn hh
  have hf : fieldSize K ^ (n/2) ≤ rate K (1/2) n := by
    unfold rate
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (fieldSize_gt_one K).le
    have ht : ((n/2 : ℕ) : ℝ)*2 ≤ (n : ℝ) := by exact_mod_cast Nat.div_mul_le_self n 2
    linarith
  rw [abs_sub_comm]
  calc
    _ ≤ 8*(n : ℝ)^4*fieldSize K^(n/2) := goldbach_weight_error K n h hn hh
    _ ≤ 8*((n : ℝ)^4*rate K (1/2) n) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf (by positivity)) (by norm_num)
    _ ≤ 8*(A*rate K c n) := mul_le_mul_of_nonneg_left (ha n) (by norm_num)
    _ = _ := by ring


theorem goldbach_unweight_pair_count (c : ℝ)
    (h : GoldbachUniformBound K (fun n h => (n : ℝ) ^ 2 * goldbachCount K n h - mainTerm K n (goldbachTarget K n h)) c) :
    GoldbachAsymptotic K c := by
  obtain ⟨C, hC, hc⟩ := h
  refine ⟨C, hC, ?_⟩
  intro n h hn hh
  have hn2 : 0 < (n : ℝ) ^ 2 := by
    have : 0 < (n : ℝ) := by exact_mod_cast hn
    positivity
  calc
    _ = |((n : ℝ) ^ 2 * goldbachCount K n h - mainTerm K n (goldbachTarget K n h)) / (n : ℝ) ^ 2| := by
      congr 1
      field_simp <;> ring
    _ = |(n : ℝ) ^ 2 * goldbachCount K n h - mainTerm K n (goldbachTarget K n h)| / (n : ℝ) ^ 2 := by
      rw [abs_div, abs_of_pos hn2]
    _ ≤ _ := div_le_div_of_nonneg_right (hc n h hn hh) hn2.le


theorem goldbach_asymptotic_from_short_and_long (delta d : ℝ)
    (hd : 0 < delta) (hd' : delta ≤ 1/4) (hdlong : 0 < d)
    (hq4 : 4 ≤ fieldSize K) (h2 : (2 : K) ≠ 0)
    (h2poly : (2 : Polynomial K) ≠ 0)
    (HS : ShortProgression K delta) (HL : GoldbachLongInput K d) :
    ∃ c : ℝ, 0 < c ∧ GoldbachAsymptotic K c := by
  let c : ℝ := min (delta/6) (min (d/2) (1/16))
  have hcpos : 0 < c := by
    dsimp [c]
    exact lt_min (by linarith) (lt_min (by linarith) (by norm_num))
  have hcs : c ≤ delta/6 := min_le_left _ _
  have hcl : c ≤ d/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hce : c ≤ 1/16 := (min_le_right _ _).trans (min_le_right _ _)
  have hs : GoldbachUniformBound K (fun n h =>
      goldbachShortPart K n h-shortMain K n (goldbachTarget K n h)) (delta/6) :=
    goldbach_short_uniform_of_progression K delta hd hd' HS h2
  have he : GoldbachUniformBound K (fun n h =>
      shortMain K n (goldbachTarget K n h)-mainTerm K n (goldbachTarget K n h)) (1/16) := by
    obtain ⟨A,hA,ha⟩ := goldbach_euler_uniform K hq4 h2
    exact ⟨A,hA,fun n h _ hh => ha n h hh⟩
  have hshort := goldbach_uniform_weaken K _ c (delta/6) hcs hs
  have heuler := goldbach_uniform_weaken K _ c (1/16) hce he
  have hlong := goldbach_long_uniform K c d (by linarith) HL
  have hdiag := goldbach_diagonal_uniform K c (by linarith) h2poly
  have hpow := goldbach_prime_power_uniform K c (by linarith)
  obtain ⟨A,hA,ha⟩ := goldbach_uniform_add K c _ _ hpow
    (goldbach_uniform_add K c _ _ hdiag
      (goldbach_uniform_add K c _ _ hshort
        (goldbach_uniform_add K c _ _ hlong heuler)))
  refine ⟨c,hcpos,goldbach_unweight_pair_count K c ⟨A,hA,?_⟩⟩
  intro n h hn hh
  have hb := ha n h hn hh
  change |(n : ℝ)^2*goldbachCount K n h-goldbachCorrelation K n h+
    ((goldbachCorrelation K n h-goldbachCoprimeCorrelation K n h)+
    ((goldbachShortPart K n h-shortMain K n (goldbachTarget K n h))+
    (goldbachLongPart K n h+
    (shortMain K n (goldbachTarget K n h)-mainTerm K n (goldbachTarget K n h)))))| ≤
    A*rate K c n at hb
  change |(n : ℝ)^2*goldbachCount K n h-mainTerm K n (goldbachTarget K n h)| ≤ A*rate K c n
  have heq : (n : ℝ)^2*goldbachCount K n h-mainTerm K n (goldbachTarget K n h) =
    (n : ℝ)^2*goldbachCount K n h-goldbachCorrelation K n h+
    ((goldbachCorrelation K n h-goldbachCoprimeCorrelation K n h)+
    ((goldbachShortPart K n h-shortMain K n (goldbachTarget K n h))+
    (goldbachLongPart K n h+
    (shortMain K n (goldbachTarget K n h)-mainTerm K n (goldbachTarget K n h))))) := by
    rw [goldbach_coprime_split K n h]
    ring
  rw [heq]
  exact hb

#print axioms goldbach_coprime_split
#print axioms goldbach_uniform_weaken
#print axioms goldbach_uniform_add
#print axioms goldbach_long_uniform
#print axioms goldbach_diagonal_uniform
#print axioms goldbach_prime_power_uniform
#print axioms goldbach_unweight_pair_count
#print axioms goldbach_asymptotic_from_short_and_long
end
end TwinGoldFqt
