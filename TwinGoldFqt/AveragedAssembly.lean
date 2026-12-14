import TwinGoldFqt.AveragedClasses

/-! A separate conditional route through the re-partitioned sums.
The coefficients in the Goldbach alternative use the signed multiplier. -/
namespace TwinGoldFqt
noncomputable section
attribute [local instance] Classical.propDecidable
variable (K : Type*) [Field K] [Fintype K]

def signedPair (n j l : ℕ) (T B Q : Polynomial K) : Prop :=
  (admissible K n T ∧ (B,Q) ∈ longEligiblePairs K n j (longSmallDegree n l) T) ∨
  (0 < n ∧ (∃ h ∈ residues K n, T = goldbachTarget K n h) ∧
    (-B,Q) ∈ longEligiblePairs K n j (longSmallDegree n l) T)

theorem signed_pair_data (n j l : ℕ) (T B Q : Polynomial K) (h2 : (2 : K) ≠ 0)
    (hjl : (j,l) ∈ longDegreeIndices n) (hs : signedPair K n j l T B Q) :
    let d := j-longSmallDegree n l
    n < 200*d ∧ Q.Monic ∧ B ≠ 0 ∧ T ≠ 0 ∧ T.natDegree ≤ n ∧
    IsCoprime B Q ∧ IsCoprime B T ∧ IsCoprime Q T ∧
    Q.natDegree+B.natDegree+d ≤ n := by
  obtain ⟨hj,hl⟩ := Finset.mem_product.mp hjl
  obtain ⟨hjr,hcut⟩ := Finset.mem_filter.mp hj
  have hjn : j ≤ n := by have := Finset.mem_range.mp hjr; omega
  have hln : l ≤ n := by have := Finset.mem_range.mp hl; omega
  obtain ⟨hk,hd,_⟩ := long_case_degree n j _ hjn hcut (longSmallDegree_le n l hln)
  dsimp only
  rcases hs with ⟨ht,hbq⟩ | ⟨_,⟨h,hh,rfl⟩,hbq⟩
  · obtain ⟨hm,hb,hq,hc⟩ := Finset.mem_filter.mp hbq
    obtain ⟨hmB,hmQ⟩ := Finset.mem_product.mp hm
    obtain ⟨hb',hbD⟩ := (mem_monics_iff K _ B).mp hmB
    obtain ⟨hq',hqD⟩ := (mem_monics_iff K _ Q).mp hmQ
    exact ⟨hd,hq',hb'.ne_zero,ht.1,ht.2.le,hc,hb,hq,by omega⟩
  · obtain ⟨ht,hdT⟩ := goldbach_target_properties K n h hh h2
    obtain ⟨hm,hb,hq,hc⟩ := Finset.mem_filter.mp hbq
    obtain ⟨hmB,hmQ⟩ := Finset.mem_product.mp hm
    obtain ⟨hb',hbD⟩ := (mem_monics_iff K _ (-B)).mp hmB
    obtain ⟨hq',hqD⟩ := (mem_monics_iff K _ Q).mp hmQ
    rw [Polynomial.natDegree_neg] at hbD
    exact ⟨hd,hq',neg_ne_zero.mp hb'.ne_zero,ht,hdT,
      by simpa using goldbach_neg_coprime K (-B) Q hc,
      by simpa using goldbach_neg_coprime K (-B) _ hb,hq,by omega⟩

/-- The remaining long input concerns only the good boxes of the new
partition. It asks for no comparison with an old complete mean. -/
def AveragedRegularInput (p : ℕ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
  ∀ n j l, (j,l) ∈ longDegreeIndices n → ∀ T B Q, signedPair K n j l T B Q →
    let d := j-longSmallDegree n l
    let u := (longBasePoint K B Q T).1
    let v := (longBasePoint K B Q T).2
    200 ≤ d → ∀ R ∈ monics K (d/100), Irreducible R → IsCoprime R (Q*B*T) →
      ∀ a ∈ residues K R.natDegree, validClass K R Q B u v a →
      let D := d-R.natDegree
      let t := fiberDim p D
      ∀ Y ∈ monics K D,
        splitRegular K (t/100) (Q*R) (B*R) (u+Q*a) (v+B*a) (Q*R*T) Y.derivative →
        |∑ Z ∈ residues K t, longAffineWeight K n l T B Q (a+R*(Y+Z^p))| ≤
          C*qpow (fieldSize K) ((t : ℝ)-c*n)

def SignedPairEstimate (c C : ℝ) : Prop :=
  ∀ n j l, (j,l) ∈ longDegreeIndices n → ∀ T B Q, signedPair K n j l T B Q →
    |(monics K (j-longSmallDegree n l)).sum (longAffineWeight K n l T B Q)| ≤
      C*qpow (fieldSize K) ((↑(j-longSmallDegree n l : ℕ) : ℝ)-c*n)

theorem averaged_signed_pairs (p : ℕ) [CharP K p] (hf : FieldSizeHypothesis K p)
    (H : AveragedRegularInput K p) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ SignedPairEstimate K c C := by
  have hp : 3 ≤ p := by
    have := hf.1.two_le
    obtain ⟨k,hk⟩ := hf.2.1
    omega
  have hq : 4096^2 ≤ Fintype.card K := by
    have hq' : (4096:ℝ)^2 ≤ fieldSize K :=
      (pow_le_pow_left₀ (by norm_num) (paper_base_large p hp) 2).trans hf.2.2.le
    unfold fieldSize at hq'
    exact_mod_cast hq'
  have hq2 : 2 ≤ fieldSize K := by
    unfold fieldSize
    exact_mod_cast (show 2 ≤ Fintype.card K by omega)
  have hq0 : 0 < fieldSize K := by linarith
  have he : 0 < splitLoss p := by unfold splitLoss; positivity
  obtain ⟨c,C,hc,hC,H⟩ := H
  obtain ⟨A,hA,hbin⟩ := canonicalDegreeLabel_uniform K (1/4800) (by norm_num) hq2
  obtain ⟨L,hL,hfac⟩ := two_pow_prime_count_uniform K (splitLoss p) he hq2
  refine ⟨min c (splitLoss p),C+(A+L*fieldSize K)+(2+fieldSize K),
    lt_min hc he,by positivity,?_⟩
  intro n j l hjl T B Q hs
  obtain ⟨hd,hQ,hB,hT,ht,hbq,_,_,hdeg⟩ := signed_pair_data K n j l T B Q
    (odd_field_two_ne_zero K p hp) hjl hs
  obtain ⟨hu,heq⟩ := longBasePoint_spec K B Q T hQ hbq
  apply averaged_pair_bound K p n _ hf.1 hp hd hq Q B T _ _ hQ hB hT ht hu heq hdeg
    A L C _ hA hL hC (min_le_right _ _) hbin hfac _ (longAffineWeight_abs K n l T B Q)
  intro hd' R hR hi hcop a ha hvalid
  dsimp only [GoodSplitBound]
  intro r hr hreg
  obtain ⟨Y,hY,rfl⟩ := long_derivative_witness K _ _ hr
  rw [derivative_fiber_power_sum K p _ hf.1 Y hY]
  apply (H n j l hjl T B Q hs hd' R hR hi hcop a ha hvalid Y hY hreg).trans
  exact mul_le_mul_of_nonneg_left (qpow_mono _ (fieldSize_gt_one K).le
    (sub_le_sub_left (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)) _)) hC

/-- Sum the eligible pairs with their actual j*l weights in either family. -/
theorem signed_long_sum (n : ℕ) (hn : 0 < n) (T : Polynomial K)
    (b : Polynomial K → Polynomial K) (c C : ℝ) (hC : 0 ≤ C) (H : SignedPairEstimate K c C)
    (hs : ∀ j l, (j,l) ∈ longDegreeIndices n → ∀ B Q,
      (B,Q) ∈ longEligiblePairs K n j (longSmallDegree n l) T → signedPair K n j l T (b B) Q) :
    |∑ j ∈ (Finset.range (n+1)).filter (fun j => cutoff n < j),
      ∑ l ∈ Finset.range (n+1), (j : ℝ)*l*
        ∑ B ∈ coprimeMonics K (n-j) T,
          ∑ Q ∈ (monics K (longSmallDegree n l)).filter
            (fun Q => IsCoprime Q T ∧ IsCoprime B Q),
            (monics K (j-longSmallDegree n l)).sum (longAffineWeight K n l T (b B) Q)| ≤
      2*C*(n : ℝ)^4*rate K c n := by
  classical
  have hq := lt_trans zero_lt_one (fieldSize_gt_one K)
  have hr : 0 ≤ rate K c n := Real.rpow_nonneg hq.le _
  rw [← Finset.sum_product']
  apply (sum_bound_card _ _ ((n : ℝ)^2*(C*rate K c n)) ?_).trans
  · have hcard : ((longDegreeIndices n).card : ℝ) ≤ 2*(n : ℝ)^2 := by
      exact_mod_cast longDegreeIndices_card n hn
    exact (mul_le_mul_of_nonneg_right hcard (by positivity)).trans (le_of_eq (by ring))
  rintro ⟨j,l⟩ hjl
  obtain ⟨hj,hl⟩ := Finset.mem_product.mp hjl
  obtain ⟨hjr,hcut⟩ := Finset.mem_filter.mp hj
  have hjn : j ≤ n := by have := Finset.mem_range.mp hjr; omega
  have hln : l ≤ n := by have := Finset.mem_range.mp hl; omega
  let k := longSmallDegree n l
  let d := j-k
  obtain ⟨hk,_,hd⟩ := long_case_degree n j k hjn hcut (longSmallDegree_le n l hln)
  rw [abs_mul]
  apply mul_le_mul (longDegreeIndices_weight n j l hjn hln) _ (abs_nonneg _) (by positivity)
  let w := fun B Q => (monics K d).sum (longAffineWeight K n l T (b B) Q)
  rw [← longEligiblePairs_sum K n j k T w]
  have hcard : ((longEligiblePairs K n j k T).card : ℝ) ≤ fieldSize K^(n-d) := by
    unfold fieldSize d
    exact_mod_cast longEligiblePairs_card K n j k T hjn hk.le
  apply (sum_bound_card _ _ (C*qpow (fieldSize K) ((d : ℝ)-c*n))
    (fun z hz => H n j l hjl T (b z.1) z.2 (hs j l hjl _ _ hz))).trans
  apply (mul_le_mul_of_nonneg_right hcard (mul_nonneg hC (qpow_nonneg _ _ hq.le))).trans
  rw [mul_left_comm,← qpow_nat,← qpow_add _ _ _ hq,Nat.cast_sub hd]
  unfold rate qpow
  exact le_of_eq (by congr 2; ring)

theorem long_inputs_of_averaged (p : ℕ) [CharP K p] (hf : FieldSizeHypothesis K p)
    (H : AveragedRegularInput K p) :
    ∃ c : ℝ, 0 < c ∧ LongDivisorEstimate K c ∧ GoldbachLongInput K c := by
  obtain ⟨c,C,hc,hC,H⟩ := averaged_signed_pairs K p hf H
  refine ⟨c,hc,⟨2*C,by positivity,?_⟩,⟨2*C,by positivity,?_⟩⟩
  · intro n h hh
    rw [longPart_actual_fibers K p n h hh.2]
    simp_rw [← derivative_normalized_partition K p]
    exact signed_long_sum K n (lt_of_le_of_lt (Nat.zero_le _) hh.2) h id c C hC H
      (fun _ _ _ _ _ hbq => .inl ⟨hh,hbq⟩)
  · intro n h hn hh
    rw [goldbachLongPart_actual_fibers K p n h hh]
    simp_rw [← derivative_normalized_partition K p,goldbach_weight_reflection]
    exact signed_long_sum K n hn (goldbachTarget K n h) (fun B => -B) c C hC H
      (fun _ _ _ _ _ hbq => .inr ⟨hn,⟨h,hh,rfl⟩,by simpa only [neg_neg] using hbq⟩)

theorem twin_and_goldbach_of_averaged (p : ℕ) [CharP K p]
    (hfield : FieldSizeHypothesis K p)
    (Hshort : ExternalProgressionSaving K (1/50))
    (Hlong : AveragedRegularInput K p) :
    TheoremOne K ∧ (∃ c : ℝ, 0 < c ∧ PrimePairAsymptotic K c) ∧
      (∃ c : ℝ, 0 < c ∧ GoldbachAsymptotic K c) := by
  obtain ⟨δ,C,d₀,hδ,hC,H⟩ := eventual_progression_of_external K Hshort
  obtain ⟨delta,hd,hd',hs⟩ := short_of_eventual_progression K δ C d₀ hδ hC H
  obtain ⟨c1,hc1',hlong,hgl⟩ := long_inputs_of_averaged K p hfield Hlong
  have hp : 3 ≤ p := by
    have hp2 := hfield.1.two_le
    obtain ⟨k,hk⟩ := hfield.2.1
    omega
  have hB := paper_base_large p hp
  have hq' : paperBase p ^ 2 < fieldSize K := hfield.2.2
  have hq4 : 4 ≤ fieldSize K := by nlinarith only [hq', hB, sq_nonneg (paperBase p - 4096)]
  have h2 := odd_field_two_ne_zero K p hp
  have h2poly : (2 : Polynomial K) ≠ 0 := by
    intro hz
    apply h2
    simpa using congrArg (Polynomial.eval (0 : K)) hz
  have hgold := goldbach_asymptotic_from_short_and_long K _ _ hd hd' hc1' hq4 h2 h2poly hs hgl
  let c : ℝ := min (delta/6) (min (c1/2) (1/16))
  have hcpos : 0 < c := by dsimp [c]; exact lt_min (by linarith) (lt_min (by linarith) (by norm_num))
  have hcs : c ≤ delta/6 := min_le_left _ _
  have hcl : c ≤ c1/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hce : c ≤ 1/16 := (min_le_right _ _).trans (min_le_right _ _)
  have hshort := uniform_weaken K _ c (delta/6) hcs
    (short_uniform_of_progression K delta hd hd' hs)
  have hlong' := long_uniform_of_estimate K c c1 (fieldSize_gt_one K) (by linarith) hlong
  have he := uniform_weaken K _ c (1/16) hce
    (euler_uniform_of_coefficients K (eulerCoefficientInput_proved K hq4))
  have hcorr := assemble K c (correlation_split K) hshort hlong' he
  refine ⟨⟨c,hcpos,hcorr⟩,⟨c,hcpos,?_⟩,hgold⟩
  exact unweight_pair_count K c (weighted_pair_count_of_inputs K c hcorr
    (prime_power_uniform K c (by linarith)))

#print axioms long_inputs_of_averaged
#print axioms twin_and_goldbach_of_averaged
#print axioms signed_pair_data
#print axioms averaged_signed_pairs
#print axioms signed_long_sum
end
end TwinGoldFqt
