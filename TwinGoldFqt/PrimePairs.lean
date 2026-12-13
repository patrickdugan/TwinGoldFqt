import TwinGoldFqt.ArithmeticTail

/-! The proper-prime-power error and the Goldbach monic partner.
The Goldbach change of variables does not assert that a fixed-shift
twin-prime estimate alone implies an additive-pair estimate. -/
namespace TwinGoldFqt
noncomputable section
variable (K : Type*) [Field K] [Fintype K]

def lowDegreeMonics (n : ℕ) : Finset (Polynomial K) := by
  classical
  exact (Finset.range (n/2+1)).biUnion (monics K)

def possibleProperPowers (n : ℕ) : Finset (Polynomial K) := by
  classical
  exact (lowDegreeMonics K n).biUnion (fun P => (Finset.range (n+1)).image (fun e => P^e))

theorem lowDegreeMonics_card (n : ℕ) :
    (lowDegreeMonics K n).card ≤ (n/2+1)*Fintype.card K^(n/2) := by
  classical
  unfold lowDegreeMonics
  calc
    _ ≤ ∑ j ∈ Finset.range (n/2+1), (monics K j).card := Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ Finset.range (n/2+1), Fintype.card K^(n/2) := by
      apply Finset.sum_le_sum
      intro j hj
      rw [monics_card]
      have hj' : j ≤ n/2 := by have := Finset.mem_range.mp hj; omega
      exact Nat.pow_le_pow_right (by have : 0 < Fintype.card K := Fintype.card_pos; omega) hj'
    _ = _ := by simp [nsmul_eq_mul]

theorem possibleProperPowers_card (n : ℕ) :
    (possibleProperPowers K n).card ≤ (n+1)^2*Fintype.card K^(n/2) := by
  classical
  unfold possibleProperPowers
  calc
    _ ≤ ∑ P ∈ lowDegreeMonics K n, ((Finset.range (n+1)).image (fun e => P^e)).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _P ∈ lowDegreeMonics K n, (n+1) := by
      apply Finset.sum_le_sum
      intro P _
      exact Finset.card_image_le.trans (le_of_eq (Finset.card_range _))
    _ = (lowDegreeMonics K n).card*(n+1) := by simp [nsmul_eq_mul]
    _ ≤ ((n/2+1)*Fintype.card K^(n/2))*(n+1) :=
      Nat.mul_le_mul_right _ (lowDegreeMonics_card K n)
    _ ≤ _ := by
      have hh : n/2+1 ≤ n+1 := by omega
      calc
        _ ≤ ((n+1)*Fintype.card K^(n/2))*(n+1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hh)
        _ = _ := by ring

theorem nonprime_nonzero_weight_is_proper (n : ℕ) (f : Polynomial K)
    (hf : f ∈ monics K n) (hi : ¬ Irreducible f)
    (hw : vonMangoldt K f ≠ 0) :
    f ∈ possibleProperPowers K n := by
  classical
  obtain ⟨P,hm,hP,e,he,hpe⟩ := vonMangoldt_nonzero_power K f hw
  have hdeg := ((mem_monics_iff K n f).mp hf).2
  rw [← hpe,hm.natDegree_pow] at hdeg
  have he2 : 2 ≤ e := by
    by_contra! h
    have he1 : e = 1 := by omega
    exact hi (by rw [← hpe,he1,pow_one]; exact hP)
  have hdpos := hP.natDegree_pos
  have hd : P.natDegree ≤ n/2 := by
    have hh := Nat.mul_le_mul_right P.natDegree he2
    omega
  have hen : e ≤ n := by
    have hh := Nat.mul_le_mul_left e (show 1 ≤ P.natDegree by omega)
    omega
  unfold possibleProperPowers lowDegreeMonics
  exact Finset.mem_biUnion.mpr ⟨P,Finset.mem_biUnion.mpr
    ⟨P.natDegree,Finset.mem_range.mpr (by omega),
      (mem_monics_iff K _ P).mpr ⟨hm,rfl⟩⟩,
    Finset.mem_image.mpr ⟨e,Finset.mem_range.mpr (by omega),hpe⟩⟩

theorem prime_vonMangoldt (n : ℕ) (f : Polynomial K) (hf : f ∈ monics K n)
    (hi : Irreducible f) : vonMangoldt K f = (n : ℝ) := by
  obtain ⟨hm,hd⟩ := (mem_monics_iff K n f).mp hf
  have h := vonMangoldt_power K f hm hi 1 (by decide)
  simpa only [pow_one,hd] using h

def exceptionalPairSet (n : ℕ) (h : Polynomial K) : Finset (Polynomial K) := by
  classical
  exact (monics K n).filter (fun f =>
    f ∈ possibleProperPowers K n ∨ f+h ∈ possibleProperPowers K n)

theorem exceptionalPairSet_card (n : ℕ) (h : Polynomial K) :
    (exceptionalPairSet K n h).card ≤ 2*(n+1)^2*Fintype.card K^(n/2) := by
  classical
  let A := (monics K n).filter (fun f => f ∈ possibleProperPowers K n)
  let B := (monics K n).filter (fun f => f+h ∈ possibleProperPowers K n)
  have he : exceptionalPairSet K n h = A ∪ B := by
    ext f
    simp [exceptionalPairSet,A,B,and_or_left]
  have ha : A.card ≤ (possibleProperPowers K n).card :=
    Finset.card_le_card (fun f hf => (Finset.mem_filter.mp hf).2)
  have hb : B.card ≤ (possibleProperPowers K n).card := by
    apply Finset.card_le_card_of_injOn (fun f => f+h)
    · intro f hf
      exact (Finset.mem_filter.mp hf).2
    · intro a _ b _ he
      exact add_right_cancel he
  rw [he]
  have h1 := Finset.card_union_le A B
  have h2 := possibleProperPowers_card K n
  calc
    _ ≤ A.card+B.card := h1
    _ ≤ (possibleProperPowers K n).card+(possibleProperPowers K n).card := Nat.add_le_add ha hb
    _ ≤ ((n+1)^2*Fintype.card K^(n/2))+((n+1)^2*Fintype.card K^(n/2)) :=
      Nat.add_le_add h2 h2
    _ = _ := by ring

def weightedPrimeIndicator (n : ℕ) (h f : Polynomial K) : ℝ := by
  classical
  exact if Irreducible f ∧ Irreducible (f+h) then (n : ℝ)^2 else 0

theorem weightedPrimeIndicator_sum (n : ℕ) (h : Polynomial K) :
    (monics K n).sum (weightedPrimeIndicator K n h) =
      (n : ℝ)^2 * pairCount K n h := by
  classical
  unfold weightedPrimeIndicator pairCount
  rw [← Finset.sum_filter]
  simp [nsmul_eq_mul,mul_comm]

theorem prime_pair_weight_error (n : ℕ) (h : Polynomial K)
    (hh : admissible K n h) :
    |correlation K n h - (n : ℝ)^2*pairCount K n h| ≤
      8*(n : ℝ)^4*fieldSize K^(n/2) := by
  classical
  have hn : 0 < n := by have := hh.2; omega
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  rw [← weightedPrimeIndicator_sum K n h]
  unfold correlation
  rw [← Finset.sum_sub_distrib]
  let E := exceptionalPairSet K n h
  have hpoint : ∀ f ∈ monics K n,
      |vonMangoldt K f * vonMangoldt K (f+h) - weightedPrimeIndicator K n h f| ≤
        if f ∈ E then (n : ℝ)^2 else 0 := by
    intro f hf
    have hf' := monic_shift K n f h hf hh.2
    by_cases hp : Irreducible f ∧ Irreducible (f+h)
    · rw [weightedPrimeIndicator,if_pos hp,
        prime_vonMangoldt K n f hf hp.1,prime_vonMangoldt K n (f+h) hf' hp.2]
      rw [← pow_two,sub_self,abs_zero]
      split_ifs <;> positivity
    · rw [weightedPrimeIndicator,if_neg hp,sub_zero,abs_of_nonneg
        (mul_nonneg (vonMangoldt_nonneg K f) (vonMangoldt_nonneg K (f+h)))]
      by_cases he : f ∈ E
      · rw [if_pos he,pow_two]
        have h1 := vonMangoldt_le_degree K f ((mem_monics_iff K n f).mp hf).1.ne_zero
        have h2 := vonMangoldt_le_degree K (f+h) ((mem_monics_iff K n (f+h)).mp hf').1.ne_zero
        rw [((mem_monics_iff K n f).mp hf).2] at h1
        rw [((mem_monics_iff K n (f+h)).mp hf').2] at h2
        exact mul_le_mul h1 h2 (vonMangoldt_nonneg K _) (by positivity)
      · rw [if_neg he]
        by_contra! hpos
        have hw1 : vonMangoldt K f ≠ 0 := fun hz => by rw [hz,zero_mul] at hpos; linarith
        have hw2 : vonMangoldt K (f+h) ≠ 0 := fun hz => by rw [hz,mul_zero] at hpos; linarith
        by_cases hi : Irreducible f
        · have hi' : ¬ Irreducible (f+h) := fun h => hp ⟨hi,h⟩
          exact he (Finset.mem_filter.mpr ⟨hf,Or.inr
            (nonprime_nonzero_weight_is_proper K n (f+h) hf' hi' hw2)⟩)
        · exact he (Finset.mem_filter.mpr ⟨hf,Or.inl
            (nonprime_nonzero_weight_is_proper K n f hf hi hw1)⟩)
  have hE : (monics K n).filter (fun f => f ∈ E) = E := by
    ext f
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2,fun h => ⟨(Finset.mem_filter.mp h).1,h⟩⟩
  have hc : (E.card : ℝ) ≤ 2*((n : ℝ)+1)^2*fieldSize K^(n/2) := by
    unfold fieldSize
    exact_mod_cast exceptionalPairSet_card K n h
  calc
    _ ≤ ∑ f ∈ monics K n, |vonMangoldt K f * vonMangoldt K (f+h) - weightedPrimeIndicator K n h f| := by
      simpa only [Real.norm_eq_abs] using norm_sum_le (monics K n)
        (fun f => vonMangoldt K f * vonMangoldt K (f+h) - weightedPrimeIndicator K n h f)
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

/-- The proper-power conversion is uniform for every smaller saving
than one half. -/
theorem prime_power_uniform (c : ℝ) (hc : c < 1/2) :
    UniformBound K (fun n h => (n : ℝ)^2*pairCount K n h-correlation K n h) c := by
  obtain ⟨A,hA,ha⟩ := polynomial_absorption (fieldSize K) c (1/2)
    (fieldSize_gt_one K) hc 4
  refine ⟨8*A,by positivity,?_⟩
  intro n h hh
  have hf : fieldSize K ^ (n/2) ≤ rate K (1/2) n := by
    unfold rate
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (fieldSize_gt_one K).le
    have ht : ((n/2 : ℕ) : ℝ)*2 ≤ (n : ℝ) := by exact_mod_cast Nat.div_mul_le_self n 2
    linarith
  rw [abs_sub_comm]
  calc
    _ ≤ 8*(n : ℝ)^4*fieldSize K^(n/2) := prime_pair_weight_error K n h hh
    _ ≤ 8*((n : ℝ)^4*rate K (1/2) n) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf (by positivity)) (by norm_num)
    _ ≤ 8*(A*rate K c n) := mul_le_mul_of_nonneg_left (ha n) (by norm_num)
    _ = _ := by ring

/-- Goldbach target with leading coefficient two. Its lower
coefficients are arbitrary; the partner map is an involution. -/
def goldbachTarget (n : ℕ) (h : Polynomial K) : Polynomial K :=
  (Polynomial.X : Polynomial K)^n+(Polynomial.X : Polynomial K)^n+h

theorem goldbach_partner_monic (n : ℕ) (h f : Polynomial K)
    (hh : h ∈ residues K n) (hf : f ∈ monics K n) :
    goldbachTarget K n h-f ∈ monics K n := by
  classical
  unfold monics at hf ⊢
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hf
  refine Finset.mem_image.mpr ⟨h-a,residues_sub K n h a hh ha,?_⟩
  unfold goldbachTarget
  ring

theorem goldbach_partner_involution (n : ℕ) (h f : Polynomial K) :
    goldbachTarget K n h-(goldbachTarget K n h-f)=f := by ring

/-- Arithmetic conversion for any injective monic partner map; this
also covers the slope-minus-one Goldbach partner. -/
def partnerExceptional (n : ℕ) (T : Polynomial K → Polynomial K) : Finset (Polynomial K) := by
  classical
  exact (monics K n).filter (fun f => f ∈ possibleProperPowers K n ∨ T f ∈ possibleProperPowers K n)

theorem partnerExceptional_card (n : ℕ) (T : Polynomial K → Polynomial K)
    (hT : Function.Injective T) :
    (partnerExceptional K n T).card ≤ 2*(n+1)^2*Fintype.card K^(n/2) := by
  classical
  let A := (monics K n).filter (fun f => f ∈ possibleProperPowers K n)
  let B := (monics K n).filter (fun f => T f ∈ possibleProperPowers K n)
  have he : partnerExceptional K n T = A ∪ B := by
    ext f
    simp [partnerExceptional,A,B,and_or_left]
  have ha : A.card ≤ (possibleProperPowers K n).card :=
    Finset.card_le_card (fun f hf => (Finset.mem_filter.mp hf).2)
  have hb : B.card ≤ (possibleProperPowers K n).card := by
    apply Finset.card_le_card_of_injOn (fun f => T f)
    · intro f hf
      exact (Finset.mem_filter.mp hf).2
    · intro a _ b _ he
      exact hT he
  rw [he]
  have h1 := Finset.card_union_le A B
  have h2 := possibleProperPowers_card K n
  calc
    _ ≤ A.card+B.card := h1
    _ ≤ (possibleProperPowers K n).card+(possibleProperPowers K n).card := Nat.add_le_add ha hb
    _ ≤ ((n+1)^2*Fintype.card K^(n/2))+((n+1)^2*Fintype.card K^(n/2)) :=
      Nat.add_le_add h2 h2
    _ = _ := by ring

def partnerCorrelation (n : ℕ) (T : Polynomial K → Polynomial K) : ℝ :=
  (monics K n).sum (fun f => vonMangoldt K f * vonMangoldt K (T f))

def partnerCount (n : ℕ) (T : Polynomial K → Polynomial K) : ℝ := by
  classical
  exact ((monics K n).filter (fun f => Irreducible f ∧ Irreducible (T f))).card

def partnerIndicator (n : ℕ) (T : Polynomial K → Polynomial K) (f : Polynomial K) : ℝ := by
  classical
  exact if Irreducible f ∧ Irreducible (T f) then (n : ℝ)^2 else 0

theorem partnerIndicator_sum (n : ℕ) (T : Polynomial K → Polynomial K) :
    (monics K n).sum (partnerIndicator K n T) = (n : ℝ)^2 * partnerCount K n T := by
  classical
  unfold partnerIndicator partnerCount
  rw [← Finset.sum_filter]
  simp [nsmul_eq_mul,mul_comm]

theorem partner_weight_error (n : ℕ) (T : Polynomial K → Polynomial K)
    (hn : 0 < n) (hT : Function.Injective T)
    (hm : ∀ f ∈ monics K n, T f ∈ monics K n) :
    |partnerCorrelation K n T - (n : ℝ)^2*partnerCount K n T| ≤
      8*(n : ℝ)^4*fieldSize K^(n/2) := by
  classical
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  rw [← partnerIndicator_sum K n T]
  unfold partnerCorrelation
  rw [← Finset.sum_sub_distrib]
  let E := partnerExceptional K n T
  have hpoint : ∀ f ∈ monics K n,
      |vonMangoldt K f * vonMangoldt K (T f) - partnerIndicator K n T f| ≤
        if f ∈ E then (n : ℝ)^2 else 0 := by
    intro f hf
    have hf' := hm f hf
    by_cases hp : Irreducible f ∧ Irreducible (T f)
    · rw [partnerIndicator,if_pos hp,
        prime_vonMangoldt K n f hf hp.1,prime_vonMangoldt K n (T f) hf' hp.2]
      rw [← pow_two,sub_self,abs_zero]
      split_ifs <;> positivity
    · rw [partnerIndicator,if_neg hp,sub_zero,abs_of_nonneg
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
    exact_mod_cast partnerExceptional_card K n T hT
  calc
    _ ≤ ∑ f ∈ monics K n, |vonMangoldt K f * vonMangoldt K (T f) - partnerIndicator K n T f| := by
      simpa only [Real.norm_eq_abs] using norm_sum_le (monics K n)
        (fun f => vonMangoldt K f * vonMangoldt K (T f) - partnerIndicator K n T f)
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

/-- Actual ordered monic Goldbach count and weighted correlation. -/
def goldbachCount (n : ℕ) (h : Polynomial K) : ℝ :=
  partnerCount K n (fun f => goldbachTarget K n h-f)

def goldbachCorrelation (n : ℕ) (h : Polynomial K) : ℝ :=
  partnerCorrelation K n (fun f => goldbachTarget K n h-f)

theorem goldbach_weight_error (n : ℕ) (h : Polynomial K)
    (hn : 0 < n) (hh : h ∈ residues K n) :
    |goldbachCorrelation K n h-(n : ℝ)^2*goldbachCount K n h| ≤
      8*(n : ℝ)^4*fieldSize K^(n/2) := by
  unfold goldbachCorrelation goldbachCount
  apply partner_weight_error K n _ hn
  · intro a b he
    have he' := congrArg (fun f : Polynomial K => goldbachTarget K n h-f) he
    simpa only [goldbach_partner_involution] using he'
  · intro f hf
    exact goldbach_partner_monic K n h f hh hf

#print axioms partnerExceptional_card
#print axioms partnerIndicator_sum
#print axioms partner_weight_error
#print axioms goldbach_weight_error

#print axioms lowDegreeMonics_card
#print axioms possibleProperPowers_card
#print axioms nonprime_nonzero_weight_is_proper
#print axioms prime_vonMangoldt
#print axioms exceptionalPairSet_card
#print axioms weightedPrimeIndicator_sum
#print axioms prime_pair_weight_error
#print axioms prime_power_uniform
#print axioms goldbach_partner_monic
#print axioms goldbach_partner_involution

end
end TwinGoldFqt
