import TwinGoldFqt.ComparisonRoute

/-! After restricting to a residue class, a prime dividing the slope is constant.
Other active primes each contribute one period, even with two translated roots.
The binomial tail still counts all geometric punctures. -/
namespace TwinGoldFqt
noncomputable section
attribute [local instance] Classical.propDecidable
variable (K : Type*) [Field K] [Fintype K]

/-- Evaluate the product through the residue field once at each prime. -/
theorem oddPair_congr (P : Polynomial K) [Fact P.Monic] [Fact (Irreducible P)]
    (a b : AdjoinRoot P) (e f : ℕ) (x y : Polynomial K) (h : P ∣ x-y) :
    (oddPair K P a b e f).2 x = (oddPair K P a b e f).2 y := by
  unfold oddPair
  split_ifs <;> simp only [rootPower,AdjoinRoot.mk_eq_mk.mpr h]

variable [DecidableEq K]

def activeDegree (P V : Polynomial K) (m : ℕ) :=
  if m = 0 ∨ P ∣ V then 0 else P.natDegree

omit [Fintype K] [DecidableEq K] in
theorem period_active (P V U : Polynomial K) (hP : P.Monic)
    (m : ℕ) (F : Polynomial K → ℝ) (hm : BoundedPeriod K m F)
    (hF : ∀ x y, P ∣ x-y → F x = F y) :
    BoundedPeriod K (activeDegree K P V m) (fun z => F (U+V*z)) := by
  refine ⟨fun z => hm.1 _,?_⟩
  unfold activeDegree
  split
  · rename_i h
    rcases h with h|h
    · obtain ⟨D,hD,hd,hper⟩ := hm.2
      refine ⟨D,hD,by omega,?_⟩
      intro x y hxy
      apply hper
      rw [add_sub_add_left_eq_sub,← mul_sub]
      exact dvd_mul_of_dvd_right hxy _
    · refine ⟨1,Polynomial.monic_one,by simp,?_⟩
      intro x y _
      apply hF
      rw [add_sub_add_left_eq_sub,← mul_sub]
      exact dvd_mul_of_dvd_left h _
  · refine ⟨P,hP,le_rfl,?_⟩
    intro x y hxy
    apply hF
    rw [add_sub_add_left_eq_sub,← mul_sub]
    exact dvd_mul_of_dvd_right hxy _

def longOddSupportDegree (p n j l : ℕ) [CharP K p] (hp : p.Prime)
    (T B Q r V : Polynomial K) : ℕ :=
  let R := fun P => oddFiberAt K P Q B (longBasePoint K B Q T).1 (longBasePoint K B Q T).2
    (longRepresentative K (j-longSmallDegree n l) r)
    (longD1 K T B Q r) (longD2 K n l T B Q r) p hp
  ∑ P ∈ longPrimeSet K n l T B Q r, activeDegree K P V (R P).1

theorem period_longOddSupport (p n j l : ℕ) [CharP K p] (hp : p.Prime)
    (T B Q r U V : Polynomial K) :
    BoundedPeriod K (longOddSupportDegree K p n j l hp T B Q r V)
      (fun z => (longOddPart K p n j l hp T B Q r).2 (U+V*z)) := by
  let R := fun P => oddFiberAt K P Q B (longBasePoint K B Q T).1 (longBasePoint K B Q T).2
    (longRepresentative K (j-longSmallDegree n l) r)
    (longD1 K T B Q r) (longD2 K n l T B Q r) p hp
  let S := longPrimeSet K n l T B Q r
  apply period_prod K S (fun P => (activeDegree K P V (R P).1,fun z => (R P).2 (U+V*z)))
  intro P hP
  by_cases h : P.Monic ∧ Irreducible P
  · apply period_active K P V U h.1 (R P).1 (R P).2
    · exact period_oddFiberAt K P Q B _ _ _ _ _ p hp
    intro x y hxy
    let _ : Fact P.Monic := ⟨h.1⟩
    let _ : Fact (Irreducible P) := ⟨h.2⟩
    simp only [R,oddFiberAt,dite_eq_left h]
    exact oddPair_congr K P _ _ _ _ x y hxy
  · simpa only [R,oddFiberAt,dite_eq_right h,activeDegree,true_or,ite_true] using period_one K

/-- Above the degree of the active support the two averages agree exactly. -/
theorem long_odd_means_eq (p n j l : ℕ) [CharP K p] (hp : p.Prime)
    (T B Q r U V : Polynomial K) (t b : ℕ)
    (ht : longOddSupportDegree K p n j l hp T B Q r V ≤ t) (hb : t ≤ b) :
    let F := (longOddPart K p n j l hp T B Q r).2
    lowMean K t (fun z => F (U+V*z)) = lowMean K b (fun z => F (U+V*z)) := by
  have h := period_longOddSupport K p n j l hp T B Q r U V
  simpa only [zero_add,one_mul] using
    (mean_periodic K _ _ h 0 1 t ht).trans (mean_periodic K _ _ h 0 1 b (ht.trans hb)).symm

/-- Two distinct odd roots over a single quadratic prime are allowed here.
All gates and positive even powers are restored by the deletion argument. -/
theorem long_difference_small_support (p n j l : ℕ) [CharP K p] (hp : p.Prime)
    (T B Q r : Polynomial K) (hT : T ≠ 0)
    (hD : longD1 K T B Q r ≠ 0) (hE : longD2 K n l T B Q r ≠ 0)
    (hr : longOddSupportDegree K p n j l hp T B Q r 1 ≤ 2)
    (ht : 0 < fiberDim p (j-longSmallDegree n l)) :
    |longRestrictedCharacterMean K p n j l hp T B Q r -
      longCompleteCharacterMean K p n j l hp T B Q r| ≤
      2 * binomialTail (longPunctureCount K n l T B Q r)
        (fiberDim p (j-longSmallDegree n l)) (1/Real.sqrt (fieldSize K)) := by
  refine long_difference_of_odd_part K p n j l hp T B Q r hT hD hE ?_ ht
  let s := longOddSupportDegree K p n j l hp T B Q r 1
  let R := longOddPart K p n j l hp T B Q r
  have h : BoundedPeriod K s R.2 := by
    simpa only [zero_add,one_mul] using period_longOddSupport K p n j l hp T B Q r 0 1
  change InteriorComparison K R.1 R.2
  intro U V w hw hwm
  have hsw : s ≤ w := hr.trans hw
  rw [mean_periodic K s _ h U V w hsw,mean_periodic K s _ h U V _ (hsw.trans hwm.le),
    sub_self,abs_zero]
  exact mul_nonneg (by norm_num) (tail_nonnegative _ _ _ (by positivity))

/-- The residual estimate is needed only below the degree of the distinct
active primes. The tail uses the same multiplicity budget as before. -/
def OddSupportComparison (p : ℕ) [CharP K p] (hp : p.Prime) : Prop :=
  ∀ n j l, (j,l) ∈ longDegreeIndices n →
    ∀ T B Q r : Polynomial K,
    ((admissible K n T ∧ (B,Q) ∈ longEligiblePairs K n j (longSmallDegree n l) T) ∨
     (0 < n ∧ (∃ h ∈ residues K n, T = goldbachTarget K n h) ∧
        (-B,Q) ∈ longEligiblePairs K n j (longSmallDegree n l) T)) →
    r ∈ derivativeValues K (j-longSmallDegree n l) →
    longD1 K T B Q r ≠ 0 → longD2 K n l T B Q r ≠ 0 →
    let t := fiberDim p (j-longSmallDegree n l)
    1 < t → t < (completeModulus K (longPrimeSet K n l T B Q r)).natDegree →
    let R := longOddPart K p n j l hp T B Q r
    ∀ U V : Polynomial K, ∀ w : ℕ, 1 < w → w < R.1 →
      w < longOddSupportDegree K p n j l hp T B Q r V →
      |lowMean K w (fun z => R.2 (U+V*z)) - lowMean K R.1 (fun z => R.2 (U+V*z))| ≤
        2 * binomialTail R.1 w (1/Real.sqrt (fieldSize K))

theorem odd_comparison_of_support (p : ℕ) [CharP K p] (hp : p.Prime)
    (H : OddSupportComparison K p hp) : OddCharacterComparison K p hp := by
  intro n j l hjl T B Q r hc hr hd he
  dsimp only
  intro ht hb U V w hw hwm
  rcases lt_or_ge w (longOddSupportDegree K p n j l hp T B Q r V) with h|h
  · exact H n j l hjl T B Q r hc hr hd he ht hb U V w hw hwm h
  rw [long_odd_means_eq K p n j l hp T B Q r U V w _ h hwm.le,sub_self,abs_zero]
  exact mul_nonneg (by norm_num) (tail_nonnegative _ _ _ (by positivity))

theorem twin_and_goldbach_of_external_and_support (p : ℕ) [CharP K p]
    (hfield : FieldSizeHypothesis K p)
    (Hshort : ExternalProgressionSaving K (1/50))
    (Hlong : OddSupportComparison K p hfield.1) :
    TheoremOne K ∧ (∃ c : ℝ, 0 < c ∧ PrimePairAsymptotic K c) ∧
      (∃ c : ℝ, 0 < c ∧ GoldbachAsymptotic K c) := by
  exact twin_and_goldbach_of_external_and_odd K p hfield Hshort
    (odd_comparison_of_support K p hfield.1 Hlong)

#print axioms long_difference_small_support
#print axioms odd_comparison_of_support
#print axioms twin_and_goldbach_of_external_and_support
#print axioms oddPair_congr
#print axioms period_active
#print axioms period_longOddSupport
#print axioms long_odd_means_eq
end
end TwinGoldFqt
