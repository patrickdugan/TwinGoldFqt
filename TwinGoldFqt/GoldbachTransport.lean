import TwinGoldFqt.PrimePairs
import TwinGoldFqt.DivisorAssembly

/-!
The elementary proper-power conversion for any injective monic-preserving
partner, including Goldbach reflection. The analytic estimate for slope
minus one is a separate problem; this module supplies no such hypothesis.
-/
namespace TwinGoldFqt
noncomputable section
attribute [local instance] Classical.propDecidable
variable (K : Type*) [Field K] [Fintype K]

def mappedCorrelation (n : ℕ) (T : Polynomial K → Polynomial K) : ℝ :=
  (monics K n).sum (fun f => vonMangoldt K f * vonMangoldt K (T f))

def mappedPairCount (n : ℕ) (T : Polynomial K → Polynomial K) : ℝ := by
  classical
  exact (((monics K n).filter (fun f => Irreducible f ∧ Irreducible (T f))).card : ℝ)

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

/-- Common prime-power support forces the two equal-degree monic
polynomials to coincide. For Goldbach the diagonal is possible, so the
twin-prime coprimality deletion cannot simply be copied. -/
theorem goldbach_coprime_or_diagonal (n : ℕ) (h f : Polynomial K)
    (hh : h ∈ residues K n) (hf : f ∈ monics K n)
    (hw : vonMangoldt K f * vonMangoldt K (goldbachTarget K n h-f) ≠ 0) :
    IsCoprime f (goldbachTarget K n h) ∨ goldbachTarget K n h-f=f := by
  classical
  let T := goldbachTarget K n h
  change vonMangoldt K f * vonMangoldt K (T-f) ≠ 0 at hw
  change IsCoprime f T ∨ T-f=f
  obtain ⟨P,hm,hi,e,he,hpe⟩ := vonMangoldt_nonzero_power K f (fun hz => hw (by simp [hz]))
  obtain ⟨R,hm',hi',k,hk,hrk⟩ := vonMangoldt_nonzero_power K (T-f) (fun hz => hw (by simp [hz]))
  by_cases hc : IsCoprime f T
  · exact Or.inl hc
  · right
    have hp : ¬ IsCoprime P T := by
      intro hp
      apply hc
      rw [← hpe]
      exact hp.pow_left
    have hd : P ∣ T := (hi.isCoprime_or_dvd T).resolve_left hp
    have hpf : P ∣ f := by
      rw [← hpe]
      obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le he
      rw [ha,pow_add,pow_one]
      exact dvd_mul_right _ _
    have hpr : P ∣ R^k := by rw [hrk]; exact dvd_sub hd hpf
    have hP' : P ∣ R := hi.prime.dvd_of_dvd_pow hpr
    have hPR := Polynomial.eq_of_monic_of_associated hm hm'
      ((hi.dvd_irreducible_iff_associated hi').mp hP')
    subst R
    have hn := ((mem_monics_iff K n f).mp hf).2
    have hn' := ((mem_monics_iff K n (T-f)).mp (goldbach_partner_monic K n h f hh hf)).2
    rw [← hpe,hm.natDegree_pow] at hn
    rw [← hrk,hm.natDegree_pow] at hn'
    have hek : e = k := by
      apply Nat.eq_of_mul_eq_mul_right hi.natDegree_pos
      omega
    rw [← hrk,← hpe,hek]

/-- In odd characteristic the reflection has at most one fixed point. -/
theorem goldbach_diagonal_card (n : ℕ) (h : Polynomial K)
    (h2 : (2 : Polynomial K) ≠ 0) :
    ((monics K n).filter (fun f => goldbachTarget K n h-f=f)).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro f hf g hg
  have hf' := (Finset.mem_filter.mp hf).2
  have hg' := (Finset.mem_filter.mp hg).2
  apply mul_left_cancel₀ h2
  linear_combination -hf'+hg'

def goldbachCoprimeCorrelation (n : ℕ) (h : Polynomial K) : ℝ :=
  (coprimeMonics K n (goldbachTarget K n h)).sum
    (fun f => vonMangoldt K f * vonMangoldt K (goldbachTarget K n h-f))

/-- The exact error budget incurred by deleting noncoprime Goldbach
terms. The only potentially nonzero deleted term is the diagonal. -/
theorem goldbach_coprime_error (n : ℕ) (h : Polynomial K)
    (hh : h ∈ residues K n) (h2 : (2 : Polynomial K) ≠ 0) :
    |goldbachCorrelation K n h-goldbachCoprimeCorrelation K n h| ≤ (n : ℝ)^2 := by
  classical
  let T := goldbachTarget K n h
  let w : Polynomial K → ℝ := fun f => vonMangoldt K f * vonMangoldt K (T-f)
  let D := (monics K n).filter (fun f => T-f=f)
  unfold goldbachCorrelation mappedCorrelation goldbachCoprimeCorrelation coprimeMonics
  change |(monics K n).sum w - ((monics K n).filter (fun f => IsCoprime f T)).sum w| ≤ _
  rw [Finset.sum_filter,← Finset.sum_sub_distrib]
  have hpt : ∀ f ∈ monics K n, |w f-(if IsCoprime f T then w f else 0)| ≤
      if f ∈ D then (n : ℝ)^2 else 0 := by
    intro f hf
    by_cases hc : IsCoprime f T
    · rw [if_pos hc,sub_self,abs_zero]
      split_ifs <;> positivity
    · rw [if_neg hc,sub_zero]
      by_cases hd : f ∈ D
      · rw [if_pos hd,abs_of_nonneg (mul_nonneg (vonMangoldt_nonneg K _) (vonMangoldt_nonneg K _)),pow_two]
        have hF := (mem_monics_iff K n f).mp hf
        have hG := (mem_monics_iff K n (T-f)).mp (goldbach_partner_monic K n h f hh hf)
        have h1 := vonMangoldt_le_degree K f hF.1.ne_zero
        have h2' := vonMangoldt_le_degree K (T-f) hG.1.ne_zero
        rw [hF.2] at h1
        rw [hG.2] at h2'
        exact mul_le_mul h1 h2' (vonMangoldt_nonneg K _) (by positivity)
      · rw [if_neg hd]
        have hz : w f=0 := by
          by_contra hn
          rcases goldbach_coprime_or_diagonal K n h f hh hf hn with hp | hp
          · exact hc hp
          · exact hd (Finset.mem_filter.mpr ⟨hf,hp⟩)
        simp [hz]
  calc
    _ ≤ ∑ f ∈ monics K n, |w f-(if IsCoprime f T then w f else 0)| := by
      simpa only [Real.norm_eq_abs] using norm_sum_le (monics K n)
        (fun f => w f-(if IsCoprime f T then w f else 0))
    _ ≤ ∑ f ∈ monics K n, if f ∈ D then (n : ℝ)^2 else 0 := Finset.sum_le_sum hpt
    _ = (D.card : ℝ)*(n : ℝ)^2 := by
      rw [← Finset.sum_filter]
      have he : (monics K n).filter (fun f => f ∈ D) = D := by
        ext f
        simp only [Finset.mem_filter]
        exact ⟨fun h => h.2,fun h => ⟨(Finset.mem_filter.mp h).1,h⟩⟩
      rw [he]
      simp [nsmul_eq_mul]
    _ ≤ _ := by
      have hc : (D.card : ℝ) ≤ 1 := by
        exact_mod_cast goldbach_diagonal_card K n h h2
      calc
        _ ≤ 1*(n : ℝ)^2 := mul_le_mul_of_nonneg_right hc (by positivity)
        _ = _ := by ring

#print axioms goldbach_coprime_or_diagonal
#print axioms goldbach_diagonal_card
#print axioms goldbach_coprime_error

/-- Exact coprime divisor expansion for the Goldbach target. The
target itself, rather than its lower-degree remainder, controls the
local obstructions and the singular factors. -/
def goldbachDivisorTerm (n j : ℕ) (h : Polynomial K) : ℝ :=
  -(j : ℝ) * ∑ C ∈ coprimeMonics K j (goldbachTarget K n h),
    mobius K C * ∑ B ∈ coprimeMonics K (n-j) (goldbachTarget K n h),
      vonMangoldt K (goldbachTarget K n h-C*B)

theorem goldbach_divisor_sum (n : ℕ) (h : Polynomial K) :
    goldbachCoprimeCorrelation K n h =
      ∑ j ∈ Finset.range (n+1), goldbachDivisorTerm K n j h := by
  classical
  let T := goldbachTarget K n h
  let w : Polynomial K → ℝ := fun C => -mobius K C*(C.natDegree : ℝ)
  let u : Polynomial K → ℝ := fun f => if IsCoprime f T then vonMangoldt K (T-f) else 0
  have h1 : goldbachCoprimeCorrelation K n h =
      ∑ f ∈ monics K n, (monicDivisors K f).sum w * u f := by
    unfold goldbachCoprimeCorrelation coprimeMonics
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro f hf
    have hm := ((mem_monics_iff K n f).mp hf).1
    have he : (monicDivisors K f).sum w = vonMangoldt K f := by
      rw [mobius_log_identity K f hm]
      simp only [w,neg_mul,Finset.sum_neg_distrib]
    rw [he]
    change (if IsCoprime f T then vonMangoldt K f * vonMangoldt K (T-f) else 0) =
      vonMangoldt K f * (if IsCoprime f T then vonMangoldt K (T-f) else 0)
    by_cases hc : IsCoprime f T <;> simp [hc]
  rw [h1,divisor_sum_reindex K n w u]
  apply Finset.sum_congr rfl
  intro j hj
  unfold goldbachDivisorTerm coprimeMonics
  rw [Finset.sum_filter,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro C hC
  have hd := ((mem_monics_iff K j C).mp hC).2
  dsimp [w,u]
  rw [hd]
  by_cases hc : IsCoprime C T
  · rw [if_pos (show IsCoprime C (goldbachTarget K n h) from hc)]
    have he : (∑ B ∈ monics K (n-j),
        if IsCoprime (C*B) T then vonMangoldt K (T-C*B) else 0) =
        ∑ B ∈ (monics K (n-j)).filter (fun B => IsCoprime B T),
          vonMangoldt K (T-C*B) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro B _
      simp only [IsCoprime.mul_left_iff,hc,true_and]
    rw [he]
    change _ = -(j : ℝ)*(mobius K C*_)
    ring
  · rw [if_neg (show ¬ IsCoprime C (goldbachTarget K n h) from hc),mul_zero]
    have he : (∑ B ∈ monics K (n-j),
        if IsCoprime (C*B) T then vonMangoldt K (T-C*B) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro B _
      simp [IsCoprime.mul_left_iff,hc]
    rw [he,mul_zero]

/-- The slope-minus-one short progression reindexing is a genuine
bijection onto the residue class of the full Goldbach target. -/
theorem goldbach_progression_reindex (n j : ℕ) (C h : Polynomial K)
    (hc : C ∈ monics K j) (hj : j ≤ n) (hh : h ∈ residues K n) :
    (monics K (n-j)).sum (fun B => vonMangoldt K (goldbachTarget K n h-C*B)) =
      progression K n C (goldbachTarget K n h) := by
  classical
  let T := goldbachTarget K n h
  obtain ⟨hm,hd⟩ := (mem_monics_iff K j C).mp hc
  unfold progression
  apply Finset.sum_bij (fun B _ => T-C*B)
  · intro B hB
    have hprod := monic_mul_mem K j (n-j) C B hc hB
    rw [Nat.add_sub_of_le hj] at hprod
    refine Finset.mem_filter.mpr ⟨goldbach_partner_monic K n h (C*B) hh hprod,?_⟩
    exact ⟨-B,by dsimp [T]; ring⟩
  · intro B _ B' _ he
    apply mul_left_cancel₀ hm.ne_zero
    linear_combination -he
  · intro G hG
    obtain ⟨hGm,hGd⟩ := Finset.mem_filter.mp hG
    obtain ⟨b,hb⟩ := hGd
    have hmon := goldbach_partner_monic K n h G hh hGm
    have he : T-G=C*(-b) := by dsimp [T]; linear_combination -hb
    have hBm := monic_factor_mem K n (T-G) C (-b) hmon hm he
    rw [hd] at hBm
    exact ⟨-b,hBm,by linear_combination he⟩
  · intros
    rfl

#print axioms goldbach_divisor_sum
#print axioms goldbach_progression_reindex

#print axioms mappedExceptionalPairSet_card
#print axioms mappedWeightedPrimeIndicator_sum
#print axioms mapped_prime_pair_weight_error
#print axioms goldbach_weight_error
#print axioms goldbach_pair_iff
end
end TwinGoldFqt
