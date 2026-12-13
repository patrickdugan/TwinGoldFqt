import TwinGoldFqt.PrimePairs

/-!
The elementary proper-power conversion for any injective monic-preserving
partner, including Goldbach reflection. The analytic estimate for slope
minus one is a separate problem; this module supplies no such hypothesis.
-/
namespace TwinGoldFqt
noncomputable section
variable (K : Type*) [Field K] [Fintype K]

def mappedCorrelation (n : ℕ) (T : Polynomial K → Polynomial K) : ℝ :=
  (monics K n).sum (fun f => vonMangoldt K f * vonMangoldt K (T f))

def mappedPairCount (n : ℕ) (T : Polynomial K → Polynomial K) : ℝ := by
  classical
  exact ((monics K n).filter (fun f => Irreducible f ∧ Irreducible (T f))).card

def mappedExceptionalPairSet (n : ℕ) (T : Polynomial K → Polynomial K) : Finset (Polynomial K) := by
  classical
  exact (monics K n).filter (fun f =>
    f ∈ possibleProperPowers K n ∨ T f ∈ possibleProperPowers K n)

theorem mappedExceptionalPairSet_card (n : ℕ) (T : Polynomial K → Polynomial K)
    (hinj : Function.Injective T) :
    (mappedExceptionalPairSet K n T).card ≤ 2*(n+1)^2*Fintype.card K^(n/2) := by
  classical
  let A := (monics K n).filter (fun f => f ∈ possibleProperPowers K n)
  let B := (monics K n).filter (fun f => T f ∈ possibleProperPowers K n)
  have he : mappedExceptionalPairSet K n T = A ∪ B := by
    ext f
    simp [mappedExceptionalPairSet,A,B,and_or_left]
  have ha : A.card ≤ (possibleProperPowers K n).card :=
    Finset.card_le_card (fun f hf => (Finset.mem_filter.mp hf).2)
  have hb : B.card ≤ (possibleProperPowers K n).card := by
    apply Finset.card_le_card_of_injOn T
    · intro f hf
      exact (Finset.mem_filter.mp hf).2
    · intro a _ b _ he
      exact hinj he
  rw [he]
  have h1 := Finset.card_union_le A B
  have h2 := possibleProperPowers_card K n
  calc
    _ ≤ A.card+B.card := h1
    _ ≤ (possibleProperPowers K n).card+(possibleProperPowers K n).card := Nat.add_le_add ha hb
    _ ≤ ((n+1)^2*Fintype.card K^(n/2))+((n+1)^2*Fintype.card K^(n/2)) :=
      Nat.add_le_add h2 h2
    _ = _ := by ring

def mappedWeightedPrimeIndicator (n : ℕ) (T : Polynomial K → Polynomial K) (f : Polynomial K) : ℝ := by
  classical
  exact if Irreducible f ∧ Irreducible (T f) then (n : ℝ)^2 else 0

theorem mappedWeightedPrimeIndicator_sum (n : ℕ) (T : Polynomial K → Polynomial K) :
    (monics K n).sum (mappedWeightedPrimeIndicator K n T) =
      (n : ℝ)^2 * mappedPairCount K n T := by
  classical
  unfold mappedWeightedPrimeIndicator mappedPairCount
  rw [← Finset.sum_filter]
  simp [nsmul_eq_mul,mul_comm]

theorem mapped_prime_pair_weight_error (n : ℕ) (T : Polynomial K → Polynomial K)
    (hn : 0 < n) (hinj : Function.Injective T)
    (hmap : ∀ f ∈ monics K n, T f ∈ monics K n) :
    |mappedCorrelation K n T - (n : ℝ)^2*mappedPairCount K n T| ≤
      8*(n : ℝ)^4*fieldSize K^(n/2) := by
  classical
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  rw [← mappedWeightedPrimeIndicator_sum K n T]
  unfold mappedCorrelation
  rw [← Finset.sum_sub_distrib]
  let E := mappedExceptionalPairSet K n T
  have hpoint : ∀ f ∈ monics K n,
      |vonMangoldt K f * vonMangoldt K (T f) - mappedWeightedPrimeIndicator K n T f| ≤
        if f ∈ E then (n : ℝ)^2 else 0 := by
    intro f hf
    have hf' := hmap f hf
    by_cases hp : Irreducible f ∧ Irreducible (T f)
    · rw [mappedWeightedPrimeIndicator,if_pos hp,
        prime_vonMangoldt K n f hf hp.1,prime_vonMangoldt K n (T f) hf' hp.2]
      rw [← pow_two,sub_self,abs_zero]
      split_ifs <;> positivity
    · rw [mappedWeightedPrimeIndicator,if_neg hp,sub_zero,abs_of_nonneg
        (mul_nonneg (vonMangoldt_nonneg K f) (vonMangoldt_nonneg K (T f)))]
      by_cases he : f ∈ E
      · rw [if_pos he,pow_two]
        have h1 := vonMangoldt_le_degree K f ((mem_monics_iff K n f).mp hf).1.ne_zero
        have h2 := vonMangoldt_le_degree K (T f) ((mem_monics_iff K n (T f)).mp hf').1.ne_zero
        rw [((mem_monics_iff K n f).mp hf).2] at h1
        rw [((mem_monics_iff K n (T f)).mp hf').2] at h2
        exact mul_le_mul h1 h2 (vonMangoldt_nonneg K _) (by positivity)
      · rw [if_neg he]
        by_contra! hpos
        have hw1 : vonMangoldt K f ≠ 0 := fun hz => by rw [hz,zero_mul] at hpos; linarith
        have hw2 : vonMangoldt K (T f) ≠ 0 := fun hz => by rw [hz,mul_zero] at hpos; linarith
        by_cases hi : Irreducible f
        · have hi' : ¬ Irreducible (T f) := fun h => hp ⟨hi,h⟩
          exact he (Finset.mem_filter.mpr ⟨hf,Or.inr
            (nonprime_nonzero_weight_is_proper K n (T f) hf' hi' hw2)⟩)
        · exact he (Finset.mem_filter.mpr ⟨hf,Or.inl
            (nonprime_nonzero_weight_is_proper K n f hf hi hw1)⟩)
  have hE : (monics K n).filter (fun f => f ∈ E) = E := by
    ext f
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2,fun h => ⟨(Finset.mem_filter.mp h).1,h⟩⟩
  have hc : (E.card : ℝ) ≤ 2*((n : ℝ)+1)^2*fieldSize K^(n/2) := by
    unfold fieldSize
    exact_mod_cast mappedExceptionalPairSet_card K n T hinj
  calc
    _ ≤ ∑ f ∈ monics K n, |vonMangoldt K f * vonMangoldt K (T f) - mappedWeightedPrimeIndicator K n T f| := by
      simpa only [Real.norm_eq_abs] using norm_sum_le (monics K n)
        (fun f => vonMangoldt K f * vonMangoldt K (T f) - mappedWeightedPrimeIndicator K n T f)
    _ ≤ ∑ f ∈ monics K n, if f ∈ E then (n : ℝ)^2 else 0 := Finset.sum_le_sum hpoint
    _ = (E.card : ℝ)*(n : ℝ)^2 := by rw [← Finset.sum_filter,hE]; simp [nsmul_eq_mul]
    _ ≤ (2*((n : ℝ)+1)^2*fieldSize K^(n/2))*(n : ℝ)^2 :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ ≤ _ := by
      have hq : 0 ≤ fieldSize K ^ (n/2) := by unfold fieldSize; positivity
      have hpow : ((n : ℝ)+1)^2 ≤ (2*(n : ℝ))^2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) _
      calc
        _ ≤ (2*(2*(n : ℝ))^2*fieldSize K^(n/2))*(n : ℝ)^2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by norm_num)) hq)
            (by positivity)
        _ = _ := by ring


def goldbachCorrelation (n : ℕ) (h : Polynomial K) : ℝ :=
  mappedCorrelation K n (fun f => goldbachTarget K n h-f)

def goldbachCount (n : ℕ) (h : Polynomial K) : ℝ :=
  mappedPairCount K n (fun f => goldbachTarget K n h-f)

theorem goldbach_weight_error (n : ℕ) (h : Polynomial K)
    (hn : 0 < n) (hh : h ∈ residues K n) :
    |goldbachCorrelation K n h - (n : ℝ)^2*goldbachCount K n h| ≤
      8*(n : ℝ)^4*fieldSize K^(n/2) := by
  unfold goldbachCorrelation goldbachCount
  apply mapped_prime_pair_weight_error K n _ hn
  · intro f g he
    linear_combination -he
  · intro f hf
    exact goldbach_partner_monic K n h f hh hf

/-- Exact Goldbach membership: the partner is forced by the equation. -/
theorem goldbach_pair_iff (n : ℕ) (h f : Polynomial K)
    (hh : h ∈ residues K n) (hf : f ∈ monics K n) :
    (Irreducible f ∧ Irreducible (goldbachTarget K n h-f)) ↔
    ∃ g ∈ monics K n, Irreducible f ∧ Irreducible g ∧
      f+g=goldbachTarget K n h := by
  constructor
  · rintro ⟨hp,hq⟩
    exact ⟨_,goldbach_partner_monic K n h f hh hf,hp,hq,by ring⟩
  · rintro ⟨g,_,hp,hq,he⟩
    have hg : goldbachTarget K n h-f=g := by linear_combination -he
    exact ⟨hp,hg.symm ▸ hq⟩

#print axioms mappedExceptionalPairSet_card
#print axioms mappedWeightedPrimeIndicator_sum
#print axioms mapped_prime_pair_weight_error
#print axioms goldbach_weight_error
#print axioms goldbach_pair_iff
end
end TwinGoldFqt
