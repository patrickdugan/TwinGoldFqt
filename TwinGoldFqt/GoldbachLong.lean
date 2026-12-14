import TwinGoldFqt.GoldbachAssembly
import TwinGoldFqt.LongReindex

/-! Exact reflected affine reindexing. No long-sum cancellation assumed. -/
namespace TwinGoldFqt
noncomputable section
attribute [local instance] Classical.propDecidable
variable (K : Type*) [Field K] [Fintype K]

theorem goldbach_neg_coprime (B Q : Polynomial K) (h : IsCoprime B Q) :
    IsCoprime (-B) Q := by
  obtain ⟨a,b,hab⟩ := h
  exact ⟨-a,b,by linear_combination hab⟩

theorem goldbach_pair_coprime (B C Q Z T : Polynomial K)
    (hB : IsCoprime B T) (hC : IsCoprime C T)
    (he : T-B*C=Q*Z) : IsCoprime Q T ∧ IsCoprime B Q := by
  have H := long_pair_coprime K (-B) C Q Z T (goldbach_neg_coprime K B T hB) hC
    (by linear_combination he)
  have hc := goldbach_neg_coprime K (-B) Q H.2
  exact ⟨H.1,by simpa only [neg_neg] using hc⟩

theorem goldbach_double_sum_reindex (n j k : ℕ) (B Q h u v : Polynomial K)
    (hB : B ∈ monics K (n-j)) (hQ : Q ∈ monics K k)
    (hu : u ∈ residues K k) (hc : IsCoprime B Q)
    (hj : j ≤ n) (hkj : k < j) (hh : h ∈ residues K n)
    (h0 : Q*v+B*u=goldbachTarget K n h) (w : Polynomial K → Polynomial K → ℝ) :
    (∑ C ∈ monics K j, ∑ Z ∈ monics K (n-k),
      if goldbachTarget K n h-B*C=Q*Z then w C Z else 0) =
    ∑ W ∈ monics K (j-k), w (u+Q*W) (v-B*W) := by
  classical
  let g : Polynomial K → ℝ := fun C =>
    ∑ Z ∈ monics K (n-k), if goldbachTarget K n h-B*C=Q*Z then w C Z else 0
  change (monics K j).sum g = _
  have hf : (monics K j).sum g =
      ((monics K j).filter (fun C => Q ∣ goldbachTarget K n h-B*C)).sum g := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro C _
    by_cases hd : Q ∣ goldbachTarget K n h-B*C
    · rw [if_pos hd]
    · rw [if_neg hd]
      dsimp [g]
      apply Finset.sum_eq_zero
      intro Z _
      exact if_neg (fun he => hd ⟨Z,he⟩)
  have hneg := goldbach_neg_coprime K B Q hc
  have hbase : Q*v-(-B)*u=goldbachTarget K n h := by linear_combination h0
  have hre := long_congruence_reindex K j k (-B) Q (goldbachTarget K n h) u v hQ hu hneg hkj hbase g
  have hfilter : (monics K j).filter (fun C => Q ∣ goldbachTarget K n h-B*C) =
      (monics K j).filter (fun C => Q ∣ goldbachTarget K n h+(-B)*C) := by
    ext C
    simp only [Finset.mem_filter,neg_mul,sub_eq_add_neg]
  rw [hf,hfilter,hre]
  apply Finset.sum_congr rfl
  intro W hW
  have hC := long_affine_monic K j k Q u W hQ hu hkj hW
  have hN := monic_mul_mem K (n-j) j B (u+Q*W) hB hC
  rw [Nat.sub_add_cancel hj] at hN
  have hNm : goldbachTarget K n h-B*(u+Q*W) ∈ monics K n :=
    goldbach_partner_monic K n h _ hh hN
  have he : goldbachTarget K n h-B*(u+Q*W)=Q*(v-B*W) := by
    linear_combination -h0
  obtain ⟨hm,hd⟩ := (mem_monics_iff K k Q).mp hQ
  have hZ := monic_factor_mem K n _ Q _ hNm hm he
  rw [hd] at hZ
  dsimp [g]
  rw [Finset.sum_eq_single (v-B*W)]
  · rw [if_pos he]
  · intro Z _ hne
    apply if_neg
    intro hz
    exact hne (mul_left_cancel₀ hm.ne_zero (hz.symm.trans he))
  · intro hn
    exact (hn hZ).elim

theorem goldbach_factor_exchange (n j k : ℕ) (h : Polynomial K)
    (w : Polynomial K → Polynomial K → Polynomial K → Polynomial K → ℝ) :
    (∑ C ∈ coprimeMonics K j (goldbachTarget K n h), ∑ B ∈ coprimeMonics K (n-j) (goldbachTarget K n h),
      ∑ Q ∈ monics K k, ∑ Z ∈ monics K (n-k),
        if goldbachTarget K n h-B*C=Q*Z then w B Q C Z else 0) =
    ∑ B ∈ coprimeMonics K (n-j) (goldbachTarget K n h),
      ∑ Q ∈ (monics K k).filter (fun Q => IsCoprime Q (goldbachTarget K n h) ∧ IsCoprime B Q),
      ∑ C ∈ coprimeMonics K j (goldbachTarget K n h), ∑ Z ∈ monics K (n-k),
        if goldbachTarget K n h-B*C=Q*Z then w B Q C Z else 0 := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro B hB
  rw [Finset.sum_comm,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro Q _
  by_cases hq : IsCoprime Q (goldbachTarget K n h) ∧ IsCoprime B Q
  · rw [if_pos hq]
  · rw [if_neg hq]
    apply Finset.sum_eq_zero
    intro C hC
    apply Finset.sum_eq_zero
    intro Z _
    apply if_neg
    intro he
    exact hq (goldbach_pair_coprime K B C Q Z (goldbachTarget K n h)
      (Finset.mem_filter.mp hB).2 (Finset.mem_filter.mp hC).2 he)

theorem goldbach_coprime_affine_sum (n j k : ℕ) (B Q h u v : Polynomial K)
    (hB : B ∈ monics K (n-j)) (hQ : Q ∈ monics K k)
    (hu : u ∈ residues K k) (hc : IsCoprime B Q)
    (hj : j ≤ n) (hkj : k < j) (hh : h ∈ residues K n)
    (h0 : Q*v+B*u=goldbachTarget K n h) (w : Polynomial K → Polynomial K → ℝ) :
    (∑ C ∈ coprimeMonics K j (goldbachTarget K n h), ∑ Z ∈ monics K (n-k),
      if goldbachTarget K n h-B*C=Q*Z then w C Z else 0) =
    ∑ W ∈ monics K (j-k),
      if IsCoprime (u+Q*W) (goldbachTarget K n h) then w (u+Q*W) (v-B*W) else 0 := by
  classical
  unfold coprimeMonics
  rw [Finset.sum_filter]
  calc
    _ = ∑ C ∈ monics K j, ∑ Z ∈ monics K (n-k),
        if goldbachTarget K n h-B*C=Q*Z then (if IsCoprime C (goldbachTarget K n h) then w C Z else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro C _
      by_cases hC : IsCoprime C (goldbachTarget K n h)
      · rw [if_pos hC]
        apply Finset.sum_congr rfl
        intro Z _
        rw [if_pos hC]
      · rw [if_neg hC]
        symm
        apply Finset.sum_eq_zero
        intro Z _
        simp [hC]
    _ = _ := goldbach_double_sum_reindex K n j k B Q h u v hB hQ hu hc hj hkj hh h0
      (fun C Z => if IsCoprime C (goldbachTarget K n h) then w C Z else 0)

theorem goldbach_divisorTerm_factor_blocks (n j : ℕ) (h : Polynomial K)
    (hj : j ≤ n) (hh : h ∈ residues K n) :
    goldbachDivisorTerm K n j h =
      ∑ l ∈ Finset.range (n+1), (j : ℝ) * (l : ℝ) *
        ∑ B ∈ coprimeMonics K (n-j) (goldbachTarget K n h),
          ∑ Q ∈ (monics K (longSmallDegree n l)).filter
            (fun Q => IsCoprime Q (goldbachTarget K n h) ∧ IsCoprime B Q),
            ∑ C ∈ coprimeMonics K j (goldbachTarget K n h),
              ∑ Z ∈ monics K (n-longSmallDegree n l),
                if goldbachTarget K n h-B*C=Q*Z then mobius K C * longSecondWeight K n l Q Z else 0 := by
  classical
  let w := fun (l : ℕ) (C B : Polynomial K) =>
    ∑ Q ∈ monics K (longSmallDegree n l),
      ∑ Z ∈ monics K (n-longSmallDegree n l),
        if goldbachTarget K n h-B*C=Q*Z then longSecondWeight K n l Q Z else 0
  have hm : ∀ C ∈ coprimeMonics K j (goldbachTarget K n h), ∀ B ∈ coprimeMonics K (n-j) (goldbachTarget K n h),
      vonMangoldt K (goldbachTarget K n h-C*B) = -(∑ l ∈ Finset.range (n+1), (l : ℝ) * w l C B) := by
    intro C hC B hB
    have hprod := monic_mul_mem K j (n-j) C B
      (Finset.mem_filter.mp hC).1 (Finset.mem_filter.mp hB).1
    rw [Nat.add_sub_of_le hj] at hprod
    have hN : goldbachTarget K n h-C*B ∈ monics K n :=
      goldbach_partner_monic K n h _ hh hprod
    simpa only [w,mul_comm B C] using second_mangoldt_compact K n (goldbachTarget K n h-C*B) hN
  unfold goldbachDivisorTerm
  calc
    _ = -(j : ℝ) * ∑ C ∈ coprimeMonics K j (goldbachTarget K n h), mobius K C *
        ∑ B ∈ coprimeMonics K (n-j) (goldbachTarget K n h),
          -(∑ l ∈ Finset.range (n+1), (l : ℝ) * w l C B) := by
      congr 1
      apply Finset.sum_congr rfl
      intro C hC
      congr 1
      exact Finset.sum_congr rfl (hm C hC)
    _ = (j : ℝ) * ∑ C ∈ coprimeMonics K j (goldbachTarget K n h),
        ∑ B ∈ coprimeMonics K (n-j) (goldbachTarget K n h), ∑ l ∈ Finset.range (n+1),
          (l : ℝ) * (mobius K C * w l C B) := by
      simp only [Finset.sum_neg_distrib,mul_neg,neg_mul,neg_neg,Finset.mul_sum,
        mul_assoc,mul_left_comm,mul_comm]
    _ = (j : ℝ) * ∑ C ∈ coprimeMonics K j (goldbachTarget K n h),
        ∑ l ∈ Finset.range (n+1), ∑ B ∈ coprimeMonics K (n-j) (goldbachTarget K n h),
          (l : ℝ) * (mobius K C * w l C B) := by
      congr 1
      apply Finset.sum_congr rfl
      intro C _
      exact Finset.sum_comm
    _ = (j : ℝ) * ∑ l ∈ Finset.range (n+1),
        ∑ C ∈ coprimeMonics K j (goldbachTarget K n h), ∑ B ∈ coprimeMonics K (n-j) (goldbachTarget K n h),
          (l : ℝ) * (mobius K C * w l C B) := by
      congr 1
      exact Finset.sum_comm
    _ = ∑ l ∈ Finset.range (n+1), (j : ℝ) * (l : ℝ) *
        ∑ C ∈ coprimeMonics K j (goldbachTarget K n h), ∑ B ∈ coprimeMonics K (n-j) (goldbachTarget K n h),
          ∑ Q ∈ monics K (longSmallDegree n l),
            ∑ Z ∈ monics K (n-longSmallDegree n l),
              if goldbachTarget K n h-B*C=Q*Z then mobius K C * longSecondWeight K n l Q Z else 0 := by
      simp only [w,Finset.mul_sum,mul_ite,mul_zero,mul_assoc,mul_left_comm,mul_comm]
      simp only [mul_ite,ite_mul,mul_zero,zero_mul]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro l _
      rw [goldbach_factor_exchange K n j (longSmallDegree n l) h
        (fun _ Q C Z => mobius K C * longSecondWeight K n l Q Z)]


def goldbachAffineWeight (n l : ℕ) (h B Q W : Polynomial K) : ℝ :=
  let u := (longBasePoint K (-B) Q (goldbachTarget K n h)).1
  let v := (longBasePoint K (-B) Q (goldbachTarget K n h)).2
  if IsCoprime (u+Q*W) (goldbachTarget K n h) then
    mobius K (u+Q*W)*longSecondWeight K n l Q (v-B*W)
  else 0

theorem goldbachLongPart_actual_fibers (p n : ℕ) [CharP K p] (h : Polynomial K)
    (hh : h ∈ residues K n) :
    goldbachLongPart K n h =
      ∑ j ∈ (Finset.range (n+1)).filter (fun j => cutoff n < j),
        ∑ l ∈ Finset.range (n+1), (j : ℝ) * (l : ℝ) *
          ∑ B ∈ coprimeMonics K (n-j) (goldbachTarget K n h),
            ∑ Q ∈ (monics K (longSmallDegree n l)).filter
              (fun Q => IsCoprime Q (goldbachTarget K n h) ∧ IsCoprime B Q),
              fieldSize K ^ fiberDim p (j-longSmallDegree n l) *
                ∑ r ∈ derivativeValues K (j-longSmallDegree n l),
                  (derivativeFiber K (j-longSmallDegree n l) r).sum
                    (goldbachAffineWeight K n l h B Q) /
                    fieldSize K ^ fiberDim p (j-longSmallDegree n l) := by
  classical
  unfold goldbachLongPart
  apply Finset.sum_congr rfl
  intro j hj
  obtain ⟨hjr,hcut⟩ := Finset.mem_filter.mp hj
  have hjn : j ≤ n := by have := Finset.mem_range.mp hjr; omega
  rw [goldbach_divisorTerm_factor_blocks K n j h hjn hh]
  apply Finset.sum_congr rfl
  intro l hl
  have hln : l ≤ n := by have := Finset.mem_range.mp hl; omega
  let k := longSmallDegree n l
  have hk : k ≤ n/2 := longSmallDegree_le n l hln
  have hkj : k < j := (long_case_degree n j k hjn hcut hk).1
  congr 1
  apply Finset.sum_congr rfl
  intro B hB
  apply Finset.sum_congr rfl
  intro Q hQ
  obtain ⟨hQm,hQh,hBQ⟩ := Finset.mem_filter.mp hQ
  obtain ⟨hm,hd⟩ := (mem_monics_iff K k Q).mp hQm
  have hb := longBasePoint_spec K (-B) Q (goldbachTarget K n h) hm
    (goldbach_neg_coprime K B Q hBQ)
  have hbase : Q*(longBasePoint K (-B) Q (goldbachTarget K n h)).2+
      B*(longBasePoint K (-B) Q (goldbachTarget K n h)).1=goldbachTarget K n h := by
    linear_combination hb.2
  rw [hd] at hb
  rw [goldbach_coprime_affine_sum K n j k B Q h
    (longBasePoint K (-B) Q (goldbachTarget K n h)).1 (longBasePoint K (-B) Q (goldbachTarget K n h)).2
    (Finset.mem_filter.mp hB).1 hQm hb.1 hBQ hjn hkj hh hbase
    (fun C Z => mobius K C * longSecondWeight K n l Q Z)]
  change (monics K (j-k)).sum (goldbachAffineWeight K n l h B Q) = _
  exact derivative_normalized_partition K p (j-k) (goldbachAffineWeight K n l h B Q)


#print axioms goldbach_neg_coprime
#print axioms goldbach_pair_coprime
#print axioms goldbach_double_sum_reindex
#print axioms goldbach_factor_exchange
#print axioms goldbach_coprime_affine_sum
#print axioms goldbach_divisorTerm_factor_blocks
#print axioms goldbachLongPart_actual_fibers
end
end TwinGoldFqt
