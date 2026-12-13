import TwinGoldFqt.LongReindex
import TwinGoldFqt.EulerTail

/-! Discharge the degree distribution and exceptional Wronskian
obligations for the actual long-divisor family. The two branches
share D1; the lower branch has no second variable character. -/
namespace TwinGoldFqt
noncomputable section
attribute [local instance] Classical.propDecidable
variable (K : Type*) [Field K] [Fintype K]

def canonicalDegreeLabel (Q H u r : Polynomial K) : ℕ :=
  if derivativeNumerator K Q u r = 0 then 0 else
    (canonicalPart K H (derivativeNumerator K Q u r)).natDegree

theorem canonicalDegreeLabel_le (d : ℕ) (Q H u r : Polynomial K)
    (hu : u.natDegree ≤ Q.natDegree) (hr : r ∈ derivativeValues K d) :
    canonicalDegreeLabel K Q H u r ≤ 2*Q.natDegree+d := by
  unfold canonicalDegreeLabel
  split_ifs with hz
  · omega
  · exact (canonicalPart_degree_le K H _ hz).trans
      (derivativeNumerator_degree K d Q u r hu hr)

/-- Extend the proven regular-bin count to the entire derivative
set by adding at most one zero numerator. The constant is uniform. -/
theorem canonicalDegreeLabel_uniform (eta : ℝ) (heta : 0 < eta)
    (hq : 2 ≤ fieldSize K) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (n d nu : ℕ) (Q H u : Polynomial K),
      Q.Monic → H ≠ 0 → Q.natDegree ≤ 2*n → H.natDegree ≤ 2*n →
      u.natDegree ≤ Q.natDegree →
      (((derivativeValues K d).filter
        (fun r => canonicalDegreeLabel K Q H u r = nu)).card : ℝ) ≤
        A*qpow (fieldSize K) ((d : ℝ)/2 + eta*(n : ℝ) + (nu : ℝ)) := by
  classical
  obtain ⟨A,hA,hb⟩ := regular_derivative_bin_uniform K eta heta hq
  refine ⟨A+1,by positivity,?_⟩
  intro n d nu Q H u hQ hH hdQ hdH hu
  let S := (derivativeValues K d).filter (fun r => canonicalDegreeLabel K Q H u r = nu)
  let Z := zeroNumeratorDerivatives K d Q u
  let R := degreeBin K (regularDerivatives K d Q u)
    (fun r => canonicalPart K H (derivativeNumerator K Q u r)) nu
  have hsub : S ⊆ Z ∪ R := by
    intro r hr
    obtain ⟨hm,hd⟩ := Finset.mem_filter.mp hr
    by_cases hz : derivativeNumerator K Q u r = 0
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hm,hz⟩))
    · apply Finset.mem_union.mpr
      right
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_filter.mpr ⟨hm,hz⟩,by simpa [canonicalDegreeLabel,hz] using hd⟩
  have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le Z R)
  have hc' : (S.card : ℝ) ≤ (Z.card : ℝ)+(R.card : ℝ) := by exact_mod_cast hc
  have hz : (Z.card : ℝ) ≤ 1 := by
    exact_mod_cast zeroNumeratorDerivatives_card K d Q u hQ.ne_zero
  have hr := hb n d nu Q H u hQ hH hdQ hdH hu
  let x := (d : ℝ)/2+eta*(n : ℝ)+(nu : ℝ)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hq1 : 1 ≤ fieldSize K := by linarith
  have hone : 1 ≤ qpow (fieldSize K) x := Real.one_le_rpow hq1 hx
  change (S.card : ℝ) ≤ (A+1)*qpow (fieldSize K) x
  change (R.card : ℝ) ≤ A*qpow (fieldSize K) x at hr
  linarith only [hc',hz,hr,hone]

theorem residue_natDegree_le (k : ℕ) (u : Polynomial K) (hu : u ∈ residues K k) :
    u.natDegree ≤ k := by
  exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    (fun m hm => (mem_residues_iff K k u).mp hu m (le_of_lt hm))

/-- Degree bound for the Wronskian directly from its factors,
without any restriction on the intercept v in the second family. -/
theorem wronskian_degree (A f : Polynomial K) :
    (A*f.derivative-A.derivative*f).natDegree ≤ A.natDegree+f.natDegree := by
  have ha := Polynomial.natDegree_derivative_le A
  have hf := Polynomial.natDegree_derivative_le f
  have h1 : (A*f.derivative).natDegree ≤ A.natDegree+f.derivative.natDegree :=
    Polynomial.natDegree_mul_le
  have h2 : (A.derivative*f).natDegree ≤ A.derivative.natDegree+f.natDegree :=
    Polynomial.natDegree_mul_le
  exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by omega) (by omega))

theorem numerator_eq_wronskian (A u W r : Polynomial K) (hr : W.derivative = r) :
    derivativeNumerator K A u r =
      A*(u+A*W).derivative-A.derivative*(u+A*W) := by
  rw [linear_family_wronskian K u A W,hr]
  unfold derivativeNumerator derivativeOffset
  ring

/-- All affine points have the stated monic degrees in both branches. -/
theorem long_affine_degrees (n j k : ℕ) (B Q h u v W : Polynomial K)
    (hB : B ∈ monics K (n-j)) (hQ : Q ∈ monics K k)
    (hu : u ∈ residues K k) (hj : j ≤ n) (hkj : k < j)
    (hh : h.natDegree < n) (h0 : Q*v-B*u=h)
    (hW : W ∈ monics K (j-k)) :
    u+Q*W ∈ monics K j ∧ v+B*W ∈ monics K (n-k) := by
  have hC := long_affine_monic K j k Q u W hQ hu hkj hW
  have hN := monic_mul_mem K (n-j) j B (u+Q*W) hB hC
  rw [Nat.sub_add_cancel hj] at hN
  have hNm : h+B*(u+Q*W) ∈ monics K n := by
    simpa only [add_comm] using monic_shift K n (B*(u+Q*W)) h hN hh
  have he : h+B*(u+Q*W)=Q*(v+B*W) := by linear_combination -h0
  obtain ⟨hm,hd⟩ := (mem_monics_iff K k Q).mp hQ
  have hZ := monic_factor_mem K n _ Q _ hNm hm he
  rw [hd] at hZ
  exact ⟨hC,hZ⟩

theorem affine_coprime_coefficients (B Q h u v W : Polynomial K)
    (hB : IsCoprime B h) (hQ : IsCoprime Q h) (h0 : Q*v-B*u=h) :
    IsCoprime (u+Q*W) Q ∧ IsCoprime (v+B*W) B := by
  obtain ⟨a,b,hab⟩ := hQ
  obtain ⟨c,e,hce⟩ := hB
  constructor
  · refine ⟨-b*B,a+b*(v+B*W),?_⟩
    linear_combination hab+b*h0
  · refine ⟨e*Q,c-e*(u+Q*W),?_⟩
    linear_combination hce+e*h0

theorem long_derivative_witness (d : ℕ) (r : Polynomial K)
    (hr : r ∈ derivativeValues K d) :
    ∃ W ∈ monics K d, W.derivative = r := by
  classical
  exact Finset.mem_image.mp hr

def longD1 (h B Q r : Polynomial K) : Polynomial K :=
  derivativeNumerator K Q (longBasePoint K B Q h).1 r

def longD2 (n l : ℕ) (h B Q r : Polynomial K) : Polynomial K :=
  if l ≤ n/2 then 1 else derivativeNumerator K B (longBasePoint K B Q h).2 r

/-- A zero Wronskian contributes exactly zero, including the branch
where the second Mobius factor is constant. -/
theorem long_zero_weight (n j l : ℕ) (h B Q W r : Polynomial K)
    (hh : admissible K n h) (hjl : (j,l) ∈ longDegreeIndices n)
    (hbq : (B,Q) ∈ longEligiblePairs K n j (longSmallDegree n l) h)
    (hW : W ∈ monics K (j-longSmallDegree n l)) (hr : W.derivative=r)
    (hz : longD1 K h B Q r = 0 ∨ longD2 K n l h B Q r = 0) :
    longAffineWeight K n l h B Q W = 0 := by
  classical
  let k := longSmallDegree n l
  have hjl' := Finset.mem_product.mp hjl
  have hj := Finset.mem_filter.mp hjl'.1
  have hjn : j ≤ n := by have := Finset.mem_range.mp hj.1; omega
  have hln : l ≤ n := by have := Finset.mem_range.mp hjl'.2; omega
  have hkj := (long_case_degree n j k hjn hj.2 (longSmallDegree_le n l hln)).1
  have hb := Finset.mem_filter.mp hbq
  have hm := Finset.mem_product.mp hb.1
  obtain ⟨hB,hQ,hBQ⟩ := hb.2
  let u := (longBasePoint K B Q h).1
  let v := (longBasePoint K B Q h).2
  obtain ⟨hQm,hQd⟩ := (mem_monics_iff K k Q).mp hm.2
  have hbase := longBasePoint_spec K B Q h hQm hBQ
  rw [hQd] at hbase
  have hdeg := long_affine_degrees K n j k B Q h u v W hm.1 hm.2 hbase.1 hjn hkj hh.2 hbase.2 hW
  have hcop := affine_coprime_coefficients K B Q h u v W hB hQ hbase.2
  have hCdeg := ((mem_monics_iff K j (u+Q*W)).mp hdeg.1).2
  have hZdeg := ((mem_monics_iff K (n-k) (v+B*W)).mp hdeg.2).2
  unfold longAffineWeight
  dsimp only
  change (if IsCoprime (u+Q*W) h then mobius K (u+Q*W) *
    longSecondWeight K n l Q (v+B*W) else 0) = 0
  rcases hz with hz | hz
  · have hD : Q*(u+Q*W).derivative-Q.derivative*(u+Q*W)=0 := by
      rw [← numerator_eq_wronskian K Q u W r hr]
      exact hz
    have hmu := zero_wronskian_mobius K (u+Q*W) Q (by omega) hcop.1 hD
    simp [hmu]
  · by_cases hl : l ≤ n/2
    · simp [longD2,hl] at hz
    · have hD : B*(v+B*W).derivative-B.derivative*(v+B*W)=0 := by
        rw [← numerator_eq_wronskian K B v W r hr]
        simpa [longD2,hl,v] using hz
      have hmu := zero_wronskian_mobius K (v+B*W) B (by omega) hcop.2 hD
      simp [longSecondWeight,hl,hmu]

#print axioms canonicalDegreeLabel_le
#print axioms canonicalDegreeLabel_uniform
#print axioms residue_natDegree_le
#print axioms wronskian_degree
#print axioms numerator_eq_wronskian
#print axioms long_affine_degrees
#print axioms affine_coprime_coefficients
#print axioms long_derivative_witness
#print axioms long_zero_weight
end
end TwinGoldFqt
