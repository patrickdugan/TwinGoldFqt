import TwinGoldFqt.ConcreteLong

/-!
Realize the remaining numerical fields of ActualLongFiberData using
the actual affine polynomials. For a regular derivative, the only
supplied local information is a pair of trace arrays with the
geometric weight/matching conditions and their two exact evaluations.
The complete product, conductor budget, degree bins and zero fibers
are fixed arithmetically.
-/
namespace TwinGoldFqt
noncomputable section
attribute [local instance] Classical.propDecidable
variable (K : Type*) [Field K] [Fintype K]

def longLabel (h B Q r : Polynomial K) : ℕ :=
  canonicalDegreeLabel K Q (Q*h) (longBasePoint K B Q h).1 r

def longPrimeSet (n l : ℕ) (h B Q r : Polynomial K) : Finset (Polynomial K) := by
  classical
  exact primeDivisors K (longD1 K h B Q r) ∪
    primeDivisors K (longD2 K n l h B Q r) ∪ primeDivisors K h

def longPunctureCount (n l : ℕ) (h B Q r : Polynomial K) : ℕ :=
  if longD1 K h B Q r = 0 ∨ longD2 K n l h B Q r = 0 then 0 else
    (longPrimeSet K n l h B Q r).sum (fun P =>
      familyPunctureBudget K Q B h (longD1 K h B Q r)
        (longD2 K n l h B Q r) P * P.natDegree)

def longRepresentative (d : ℕ) (r : Polynomial K) : Polynomial K :=
  if H : ∃ W ∈ monics K d, W.derivative=r then Classical.choose H else 0

theorem longRepresentative_spec (d : ℕ) (r : Polynomial K)
    (hr : r ∈ derivativeValues K d) :
    longRepresentative K d r ∈ monics K d ∧
      (longRepresentative K d r).derivative=r := by
  classical
  have H := long_derivative_witness K d r hr
  unfold longRepresentative
  rw [dif_pos H]
  exact Classical.choose_spec H

theorem longLabel_degree (n j l : ℕ) (h B Q r : Polynomial K)
    (hjl : (j,l) ∈ longDegreeIndices n)
    (hbq : (B,Q) ∈ longEligiblePairs K n j (longSmallDegree n l) h)
    (hr : r ∈ derivativeValues K (j-longSmallDegree n l)) :
    longLabel K h B Q r ≤ 2*n := by
  classical
  let k := longSmallDegree n l
  have hjl' := Finset.mem_product.mp hjl
  have hj := Finset.mem_filter.mp hjl'.1
  have hjn : j ≤ n := by have := Finset.mem_range.mp hj.1; omega
  have hln : l ≤ n := by have := Finset.mem_range.mp hjl'.2; omega
  have hk := longSmallDegree_le n l hln
  have hkj := (long_case_degree n j k hjn hj.2 hk).1
  have hb := Finset.mem_filter.mp hbq
  have hm := Finset.mem_product.mp hb.1
  obtain ⟨hQ,hQd⟩ := (mem_monics_iff K k Q).mp hm.2
  have hbase := longBasePoint_spec K B Q h hQ hb.2.2.2
  have hu := residue_natDegree_le K Q.natDegree _ hbase.1
  have hlabel := canonicalDegreeLabel_le K (j-k) Q (Q*h) (longBasePoint K B Q h).1 r hu hr
  change longLabel K h B Q r ≤ _
  change canonicalDegreeLabel K Q (Q*h) (longBasePoint K B Q h).1 r ≤ _
  rw [hQd] at hlabel
  omega

theorem longLabel_uniform (hq : 2 ≤ fieldSize K) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n h, admissible K n h →
      ∀ j l, (j,l) ∈ longDegreeIndices n →
      ∀ B Q, (B,Q) ∈ longEligiblePairs K n j (longSmallDegree n l) h →
      ∀ nu : ℕ, (((derivativeValues K (j-longSmallDegree n l)).filter
        (fun r => longLabel K h B Q r = nu)).card : ℝ) ≤
        A*qpow (fieldSize K) (((j-longSmallDegree n l : ℕ) : ℝ)/2+
          (n : ℝ)/4800+(nu : ℝ)) := by
  obtain ⟨A,hA,hbins⟩ := canonicalDegreeLabel_uniform K (1/4800) (by norm_num) hq
  refine ⟨A,hA,?_⟩
  intro n h hh j l hjl B Q hbq nu
  let k := longSmallDegree n l
  have hjl' := Finset.mem_product.mp hjl
  have hln : l ≤ n := by have := Finset.mem_range.mp hjl'.2; omega
  have hk := longSmallDegree_le n l hln
  have hb := Finset.mem_filter.mp hbq
  have hm := Finset.mem_product.mp hb.1
  obtain ⟨hQ,hQd⟩ := (mem_monics_iff K k Q).mp hm.2
  have hbase := longBasePoint_spec K B Q h hQ hb.2.2.2
  have hu := residue_natDegree_le K Q.natDegree _ hbase.1
  have hdegQ : Q.natDegree ≤ 2*n := by omega
  have hdegH : (Q*h).natDegree ≤ 2*n := by
    have h := Polynomial.natDegree_mul_le (p := Q) (q := h)
    have hh' := hh.2
    omega
  have hcount := hbins n (j-k) nu Q (Q*h) (longBasePoint K B Q h).1 hQ
    (mul_ne_zero hQ.ne_zero hh.1) hdegQ hdegH hu
  simpa only [k,longLabel,show (1/4800 : ℝ)*(n : ℝ)=(n : ℝ)/4800 by ring] using! hcount

/-- The sum of the two numerator degrees is at most 2n, by applying
the Wronskian degree bound to an actual point of the derivative fiber. -/
theorem long_numerator_degree_sum (n j l : ℕ) (h B Q r : Polynomial K)
    (hh : admissible K n h) (hjl : (j,l) ∈ longDegreeIndices n)
    (hbq : (B,Q) ∈ longEligiblePairs K n j (longSmallDegree n l) h)
    (hr : r ∈ derivativeValues K (j-longSmallDegree n l)) :
    (longD1 K h B Q r).natDegree+(longD2 K n l h B Q r).natDegree ≤ 2*n := by
  classical
  let k := longSmallDegree n l
  have hjl' := Finset.mem_product.mp hjl
  have hj := Finset.mem_filter.mp hjl'.1
  have hjn : j ≤ n := by have := Finset.mem_range.mp hj.1; omega
  have hln : l ≤ n := by have := Finset.mem_range.mp hjl'.2; omega
  have hk := longSmallDegree_le n l hln
  have hkj := (long_case_degree n j k hjn hj.2 hk).1
  have hb := Finset.mem_filter.mp hbq
  have hm := Finset.mem_product.mp hb.1
  obtain ⟨hQ,hQd⟩ := (mem_monics_iff K k Q).mp hm.2
  have hBd := ((mem_monics_iff K (n-j) B).mp hm.1).2
  have hbase := longBasePoint_spec K B Q h hQ hb.2.2.2
  rw [hQd] at hbase
  obtain ⟨W,hW,hWr⟩ := long_derivative_witness K (j-k) r hr
  let u := (longBasePoint K B Q h).1
  let v := (longBasePoint K B Q h).2
  have hdeg := long_affine_degrees K n j k B Q h u v W hm.1 hm.2
    hbase.1 hjn hkj hh.2 hbase.2 hW
  have hC := ((mem_monics_iff K j (u+Q*W)).mp hdeg.1).2
  have hZ := ((mem_monics_iff K (n-k) (v+B*W)).mp hdeg.2).2
  have hD1 : (longD1 K h B Q r).natDegree ≤ k+j := by
    unfold longD1
    rw [numerator_eq_wronskian K Q u W r hWr]
    have h := wronskian_degree K Q (u+Q*W)
    rw [hQd,hC] at h
    exact h
  have hD2 : (longD2 K n l h B Q r).natDegree ≤ (n-j)+(n-k) := by
    unfold longD2
    split_ifs
    · simp
    · rw [numerator_eq_wronskian K B v W r hWr]
      have h := wronskian_degree K B (v+B*W)
      rw [hBd,hZ] at h
      exact h
  omega

theorem longPunctureCount_le (n j l : ℕ) (h B Q r : Polynomial K)
    (hh : admissible K n h) (hjl : (j,l) ∈ longDegreeIndices n)
    (hbq : (B,Q) ∈ longEligiblePairs K n j (longSmallDegree n l) h)
    (hr : r ∈ derivativeValues K (j-longSmallDegree n l)) :
    longPunctureCount K n l h B Q r ≤ 3*n := by
  classical
  unfold longPunctureCount
  split_ifs with hz
  · omega
  · push_neg at hz
    have hs : ∀ P ∈ longPrimeSet K n l h B Q r, P.Monic ∧ Irreducible P := by
      intro P hp
      unfold longPrimeSet at hp
      rcases Finset.mem_union.mp hp with hP | hP
      · rcases Finset.mem_union.mp hP with hP | hP
        · exact ⟨(primeDivisor_properties K _ P hP).1,(primeDivisor_properties K _ P hP).2.1⟩
        · exact ⟨(primeDivisor_properties K _ P hP).1,(primeDivisor_properties K _ P hP).2.1⟩
      · exact ⟨(primeDivisor_properties K _ P hP).1,(primeDivisor_properties K _ P hP).2.1⟩
    exact (familyPunctureBudget_total K Q B h _ _ hz.1 hz.2 hh.1
      (longPrimeSet K n l h B Q r) hs n
      (long_numerator_degree_sum K n j l h B Q r hh hjl hbq hr) hh.2).le

def actualCompleteProduct (p n j l : ℕ) [CharP K p] (hp : p.Prime)
    (h B Q r : Polynomial K) : ℝ :=
  (longPrimeSet K n l h B Q r).prod (fun P =>
    completeMeanAt K P Q B (longBasePoint K B Q h).1 (longBasePoint K B Q h).2
      h (longRepresentative K (j-longSmallDegree n l) r)
      (longD1 K h B Q r) (longD2 K n l h B Q r) p hp)

theorem actualCompleteProduct_bound (p n j l : ℕ) [CharP K p]
    (hp : p.Prime) (hodd : p ≠ 2) (h B Q r : Polynomial K)
    (hh : h ≠ 0)
    (hbq : (B,Q) ∈ longEligiblePairs K n j (longSmallDegree n l) h)
    (hz : longD1 K h B Q r ≠ 0) :
    |actualCompleteProduct K p n j l hp h B Q r| ≤
      qpow (fieldSize K) (-(longLabel K h B Q r : ℝ)) := by
  classical
  have hb := Finset.mem_filter.mp hbq
  have hm := Finset.mem_product.mp hb.1
  have hQ := ((mem_monics_iff K _ Q).mp hm.2).1
  have hbase := longBasePoint_spec K B Q h hQ hb.2.2.2
  have hsub : ordinaryFactors K (Q*h) (longD1 K h B Q r) ⊆ longPrimeSet K n l h B Q r := by
    intro P hP
    have h₁ := Finset.mem_filter.mp hP
    have h₂ := Finset.mem_filter.mp h₁.1
    have h₃ : P ∈ primeDivisors K (longD1 K h B Q r) := by
      rw [← factorSupport_eq_primeDivisors K _ hz]
      exact h₂.1
    unfold longPrimeSet
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl h₃)))
  unfold actualCompleteProduct
  have hprod := completeMean_product K Q B (longBasePoint K B Q h).1
    (longBasePoint K B Q h).2 h (longRepresentative K (j-longSmallDegree n l) r)
    (longD1 K h B Q r) (longD2 K n l h B Q r) p hp hodd hbase.2 hQ.ne_zero hh
    (fieldSize_gt_one K).le (longPrimeSet K n l h B Q r) hsub
  have hlabel : longLabel K h B Q r = (canonicalPart K (Q*h) (longD1 K h B Q r)).natDegree := by
    unfold longLabel canonicalDegreeLabel
    change (if longD1 K h B Q r = 0 then 0 else _) = _
    rw [if_neg hz]
    rfl
  rw [hlabel]
  exact hprod

/-- The classical input is now restricted to regular derivative
fibers, with the actual local product, actual dimension and puncture
budget. The scalar includes all resultant normalization factors and
the constant second Mobius factor in the lower branch. -/
structure RegularFiberTrace (p n j l : ℕ) [CharP K p] (hp : p.Prime)
    (h B Q r : Polynomial K) where
  a : ℕ → ℝ
  b : ℕ → ℝ
  scalar : ℝ
  scalarBound : |scalar| ≤ 1
  matchLow : ∀ i ∈ Finset.range (longPunctureCount K n l h B Q r+1),
    i < fiberDim p (j-longSmallDegree n l)-1 → a i = b i
  weightA : ∀ i ∈ Finset.range (longPunctureCount K n l h B Q r+1),
    |a i| ≤ (Nat.choose (longPunctureCount K n l h B Q r) i : ℝ) *
      (1/Real.sqrt (fieldSize K))^i
  weightB : ∀ i ∈ Finset.range (longPunctureCount K n l h B Q r+1),
    |b i| ≤ (Nat.choose (longPunctureCount K n l h B Q r) i : ℝ) *
      (1/Real.sqrt (fieldSize K))^i
  fullTrace : (Finset.range (longPunctureCount K n l h B Q r+1)).sum b =
    scalar * actualCompleteProduct K p n j l hp h B Q r
  restrictedTrace : (Finset.range (longPunctureCount K n l h B Q r+1)).sum a =
    (derivativeFiber K (j-longSmallDegree n l) r).sum
      (longAffineWeight K n l h B Q) / fieldSize K^fiberDim p (j-longSmallDegree n l)

/-- Unlike ActualLongInput, this supplies no free degree labels,
degree distributions, numerical local-mean bounds, conductor bounds,
or data on vanishing Wronskians. It remains a geometric hypothesis. -/
def RegularLongTraceInput (p : ℕ) [CharP K p] (hp : p.Prime) : Prop :=
  ∀ n h, admissible K n h →
    ∀ j l, (j,l) ∈ longDegreeIndices n →
    ∀ B Q, (B,Q) ∈ longEligiblePairs K n j (longSmallDegree n l) h →
    ∀ r ∈ derivativeValues K (j-longSmallDegree n l),
    longD1 K h B Q r ≠ 0 → longD2 K n l h B Q r ≠ 0 →
    Nonempty (RegularFiberTrace K p n j l hp h B Q r)

theorem actualLongInput_of_regular_traces (p : ℕ) [CharP K p] (hp : p.Prime)
    (hodd : p ≠ 2) (hq : 2 ≤ fieldSize K)
    (H : RegularLongTraceInput K p hp) : ActualLongInput K p := by
  classical
  obtain ⟨A,hA,hbins⟩ := longLabel_uniform K hq
  refine ⟨A,hA,?_⟩
  intro n h hh j l hjl bq hbq
  let B := bq.1
  let Q := bq.2
  have hbq' : (B,Q) ∈ longEligiblePairs K n j (longSmallDegree n l) h := hbq
  let d := j-longSmallDegree n l
  let valid : Polynomial K → Prop := fun r =>
    r ∈ derivativeValues K d ∧ longD1 K h B Q r ≠ 0 ∧ longD2 K n l h B Q r ≠ 0
  let data : (r : Polynomial K) → valid r → RegularFiberTrace K p n j l hp h B Q r :=
    fun r hr => Classical.choice (H n h hh j l hjl B Q hbq' r hr.1 hr.2.1 hr.2.2)
  let a : Polynomial K → ℕ → ℝ := fun r i => if hr : valid r then (data r hr).a i else 0
  let b : Polynomial K → ℕ → ℝ := fun r i => if hr : valid r then (data r hr).b i else 0
  refine ⟨{
    degreeA := longLabel K h B Q
    conductor := longPunctureCount K n l h B Q
    traceA := a
    traceB := b
    degreeBound := fun r hr => longLabel_degree K n j l h B Q r hjl hbq' hr
    conductorBound := fun r hr => longPunctureCount_le K n j l h B Q r hh hjl hbq' hr
    traceMatch := ?_
    weightA := ?_
    weightB := ?_
    localMean := ?_
    degreeCount := fun k _ => hbins n h hh j l hjl B Q hbq' k
    normalized := ?_ }⟩
  · intro r hr i hi hlow
    by_cases hvr : valid r
    · simpa only [a,b,dif_pos hvr] using (data r hvr).matchLow i hi hlow
    · simp [a,b,hvr]
  · intro r hr i hi
    by_cases hvr : valid r
    · simpa only [a,dif_pos hvr] using (data r hvr).weightA i hi
    · simp only [a,dif_neg hvr,abs_zero]
      positivity
  · intro r hr i hi
    by_cases hvr : valid r
    · simpa only [b,dif_pos hvr] using (data r hvr).weightB i hi
    · simp only [b,dif_neg hvr,abs_zero]
      positivity
  · intro r hr
    by_cases hvr : valid r
    · simp only [b,dif_pos hvr]
      rw [(data r hvr).fullTrace,abs_mul]
      calc
        _ ≤ 1*|actualCompleteProduct K p n j l hp h B Q r| :=
          mul_le_mul_of_nonneg_right (data r hvr).scalarBound (abs_nonneg _)
        _ ≤ _ := by
          rw [one_mul]
          exact actualCompleteProduct_bound K p n j l hp hodd h B Q r hh.1 hbq' hvr.2.1
    · simp only [b,dif_neg hvr,Finset.sum_const_zero,abs_zero]
      exact qpow_nonneg _ _ (by have := fieldSize_gt_one K; linarith)
  · intro r hr
    by_cases hvr : valid r
    · simpa only [a,dif_pos hvr] using (data r hvr).restrictedTrace
    · have hz : longD1 K h B Q r = 0 ∨ longD2 K n l h B Q r = 0 := by
        by_contra! hz
        exact hvr ⟨hr,hz.1,hz.2⟩
      have hsum : (derivativeFiber K d r).sum (longAffineWeight K n l h B Q) = 0 := by
        apply Finset.sum_eq_zero
        intro W hW
        obtain ⟨hWm,hWr⟩ := Finset.mem_filter.mp hW
        exact long_zero_weight K n j l h B Q W r hh hjl hbq' hWm hWr hz
      change (Finset.range (longPunctureCount K n l h B Q r+1)).sum (a r) =
        (derivativeFiber K d r).sum (longAffineWeight K n l h B Q) /
          fieldSize K^fiberDim p d
      simp [a,hvr,hsum]

theorem prime_pairs_from_regular_traces (p : ℕ) [CharP K p]
    (hfield : FieldSizeHypothesis K p)
    (S : ResidueTrace K) (R : RootTraceData K) (U : UnitTraceData K)
    (hbase : ResidueBaseIdentity K S) (hr : RootTraceFormula K S R)
    (hw : RootLowWeights K R) (hh : BoundaryHighComparison K R)
    (hu : UnitTraceFormula K S U) (hc : UnitCoefficientBound K U)
    (hl : LerayMultiplicity K U) (hq : QuadricBettiInput K U)
    (H : RegularLongTraceInput K p hfield.1) (HE : EulerCoefficientInput K) :
    ∃ c : ℝ, 0 < c ∧ TheoremOne K ∧ PrimePairAsymptotic K c := by
  have hp : 3 ≤ p := by
    have h := hfield.1.two_le
    obtain ⟨k,hk⟩ := hfield.2.1
    omega
  have hq' : 2 ≤ fieldSize K := by
    unfold fieldSize
    exact_mod_cast (show 2 ≤ Fintype.card K from Fintype.one_lt_card)
  have Hactual := actualLongInput_of_regular_traces K p hfield.1 (by omega) hq' H
  exact prime_pairs_from_geometric_and_euler K p hfield S R U hbase hr hw hh hu hc hl hq
    (longExpansion_of_actual_input K p hp Hactual) HE

#print axioms longRepresentative_spec
#print axioms longLabel_degree
#print axioms longLabel_uniform
#print axioms long_numerator_degree_sum
#print axioms longPunctureCount_le
#print axioms actualCompleteProduct_bound
#print axioms actualLongInput_of_regular_traces
#print axioms prime_pairs_from_regular_traces

end
end TwinGoldFqt
