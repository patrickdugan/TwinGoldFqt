import TwinGoldFqt.ArithmeticTail

/-! Exact finite reindexing of equation (1), with no asymptotic or
cohomological input. The same identity yields the arithmetic mean
by convolution with the constant monic-count sequence. -/
namespace TwinGoldFqt
open UniqueFactorizationMonoid
noncomputable section
attribute [local instance] Classical.propDecidable
variable (K : Type*) [Field K] [Fintype K]

theorem sum_divisors_by_degree (n : ℕ) (f : Polynomial K)
    (hf : f ∈ monics K n) (w : Polynomial K → ℝ) :
    (monicDivisors K f).sum w =
      ∑ j ∈ Finset.range (n+1), ∑ C ∈ monics K j, if C ∣ f then w C else 0 := by
  classical
  have hd := ((mem_monics_iff K n f).mp hf).2
  unfold monicDivisors
  rw [hd,Finset.sum_biUnion]
  · simp only [Finset.sum_filter]
  · intro j _ k _ hne
    apply Finset.disjoint_left.mpr
    intro C hj hk
    have h1 := ((mem_monics_iff K j C).mp (Finset.mem_filter.mp hj).1).2
    have h2 := ((mem_monics_iff K k C).mp (Finset.mem_filter.mp hk).1).2
    exact hne (h1.symm.trans h2)

theorem monic_divisor_reindex (n j : ℕ) (C : Polynomial K)
    (hc : C ∈ monics K j) (hj : j ≤ n) (w : Polynomial K → ℝ) :
    (∑ f ∈ monics K n, if C ∣ f then w f else 0) =
      ∑ B ∈ monics K (n-j), w (C*B) := by
  classical
  obtain ⟨hm,hd⟩ := (mem_monics_iff K j C).mp hc
  rw [← Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun B _ => C*B)
  · intro B hB
    have hprod := monic_mul_mem K j (n-j) C B hc hB
    rw [Nat.add_sub_of_le hj] at hprod
    exact Finset.mem_filter.mpr ⟨hprod, dvd_mul_right _ _⟩
  · intro B _ B' _ he
    exact mul_left_cancel₀ hm.ne_zero he
  · intro f hf
    obtain ⟨hfm,hfd⟩ := Finset.mem_filter.mp hf
    obtain ⟨B,hB⟩ := hfd
    have hb := monic_factor_mem K n f C B hfm hm hB
    rw [hd] at hb
    exact ⟨B,hb,hB.symm⟩
  · intros
    rfl

/-- Exact two-variable monic divisor convolution. -/
theorem divisor_sum_reindex (n : ℕ) (w u : Polynomial K → ℝ) :
    (∑ f ∈ monics K n, (monicDivisors K f).sum w * u f) =
      ∑ j ∈ Finset.range (n+1), ∑ C ∈ monics K j,
        w C * ∑ B ∈ monics K (n-j), u (C*B) := by
  classical
  calc
    _ = ∑ f ∈ monics K n, ∑ j ∈ Finset.range (n+1),
          ∑ C ∈ monics K j, if C ∣ f then w C * u f else 0 := by
      apply Finset.sum_congr rfl
      intro f hf
      rw [sum_divisors_by_degree K n f hf,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro C _
      split_ifs <;> simp
    _ = ∑ j ∈ Finset.range (n+1), ∑ f ∈ monics K n,
          ∑ C ∈ monics K j, if C ∣ f then w C * u f else 0 :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro C hc
      have hjn : j ≤ n := by have := Finset.mem_range.mp hj; omega
      have he : (∑ f ∈ monics K n, if C ∣ f then w C * u f else 0) =
          w C * ∑ f ∈ monics K n, if C ∣ f then u f else 0 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro f _
        split_ifs <;> simp
      rw [he,monic_divisor_reindex K n j C hc hjn u]

theorem mobius_divisor_sum (f : Polynomial K) (hm : f.Monic) :
    (monicDivisors K f).sum (mobius K) = if f = 1 then 1 else 0 := by
  classical
  have hf := hm.ne_zero
  have hs : (squarefreeDivisors K f).sum (mobius K) =
      (monicDivisors K f).sum (mobius K) := by
    unfold squarefreeDivisors
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro C _
    by_cases h : Squarefree C
    · simp [h]
    · simp [h,mobius]
  rw [← hs,squarefree_divisor_image K f hf,subsetProducts,Finset.sum_image]
  · have he : ∀ t ∈ (primeDivisors K f).powerset,
        mobius K (∏ P ∈ t,P) = (-1 : ℝ)^t.card := by
      intro t ht
      have hp : ∀ P ∈ t, P.Monic ∧ Irreducible P := fun P hP =>
        let hh := primeDivisor_properties K f P (Finset.mem_powerset.mp ht hP)
        ⟨hh.1,hh.2.1⟩
      have hmon := Polynomial.monic_prod_of_monic t _ (fun P hP => (hp P hP).1)
      have hsq := squarefree_monic_prime_product K t (fun P hP => ⟨(hp P hP).1,(hp P hP).2.prime⟩)
      unfold mobius
      rw [if_pos ⟨hmon.ne_zero,hsq⟩,prime_product_support K t hp]
    rw [Finset.sum_congr rfl he,alternating_subsets]
    by_cases h : f = 1
    · subst f
      have hD : primeDivisors K (1 : Polynomial K) = ∅ := by
        rw [← factorSupport_eq_primeDivisors K _ one_ne_zero]
        simp [factorSupport]
      simp [hD]
    · have hn : (primeDivisors K f).Nonempty := by
        by_contra hnot
        have hempty := Finset.not_nonempty_iff_eq_empty.mp hnot
        have hF := factor_product K f
        rw [hm.leadingCoeff,map_one,one_mul,factorSupport_eq_primeDivisors K f hf,
          hempty,Finset.prod_empty] at hF
        exact h hF.symm
      simp [h,hn]
  · intro a ha b hb he
    have hpa : ∀ P ∈ a, P.Monic ∧ Irreducible P := fun P hP =>
      let hh := primeDivisor_properties K f P (Finset.mem_powerset.mp ha hP)
      ⟨hh.1,hh.2.1⟩
    have hpb : ∀ P ∈ b, P.Monic ∧ Irreducible P := fun P hP =>
      let hh := primeDivisor_properties K f P (Finset.mem_powerset.mp hb hP)
      ⟨hh.1,hh.2.1⟩
    dsimp only at he
    rw [← prime_product_support K a hpa,← prime_product_support K b hpb,he]

/-- Exact equation (1), prior to the short/long split. -/
theorem correlation_divisor_sum (n : ℕ) (h : Polynomial K)
    (hh : admissible K n h) :
    correlation K n h = ∑ j ∈ Finset.range (n+1), divisorTerm K n j h := by
  classical
  let w : Polynomial K → ℝ := fun C => -mobius K C * (C.natDegree : ℝ)
  let u : Polynomial K → ℝ := fun f => if IsCoprime f h then vonMangoldt K (f+h) else 0
  have h1 : correlation K n h =
      ∑ f ∈ monics K n, (monicDivisors K f).sum w * u f := by
    unfold correlation
    apply Finset.sum_congr rfl
    intro f hf
    have hm := ((mem_monics_iff K n f).mp hf).1
    have he : (monicDivisors K f).sum w = vonMangoldt K f := by
      rw [mobius_log_identity K f hm]
      simp only [w,neg_mul,Finset.sum_neg_distrib]
    rw [he]
    dsimp [u]
    by_cases hc : IsCoprime f h
    · rw [if_pos hc]
    · rw [if_neg hc,mul_zero]
      by_contra hn
      exact hc (coprime_of_common_weight K n f h hf hh hn)
  rw [h1,divisor_sum_reindex K n w u]
  apply Finset.sum_congr rfl
  intro j hj
  unfold divisorTerm coprimeMonics
  rw [Finset.sum_filter,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro C hC
  have hd := ((mem_monics_iff K j C).mp hC).2
  dsimp [w,u]
  rw [hd]
  by_cases hc : IsCoprime C h
  · rw [if_pos hc]
    have he : (∑ B ∈ monics K (n-j),
        if IsCoprime (C*B) h then vonMangoldt K (C*B+h) else 0) =
        ∑ B ∈ (monics K (n-j)).filter (fun B => IsCoprime B h),
          vonMangoldt K (h+C*B) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro B _
      simp only [IsCoprime.mul_left_iff,hc,true_and,add_comm (C*B) h]
    rw [he]
    ring
  · rw [if_neg hc,mul_zero]
    have he : (∑ B ∈ monics K (n-j),
        if IsCoprime (C*B) h then vonMangoldt K (C*B+h) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro B _
      simp [IsCoprime.mul_left_iff,hc]
    rw [he,mul_zero]

theorem correlation_split (n : ℕ) (h : Polynomial K) (hh : admissible K n h) :
    correlation K n h = shortPart K n h + longPart K n h := by
  classical
  rw [correlation_divisor_sum K n h hh]
  unfold shortPart longPart
  have hcut : cutoff n ≤ n := by unfold cutoff; omega
  have he : (Finset.range (n+1)).filter (fun j => j ≤ cutoff n) =
      Finset.range (cutoff n+1) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_range]
    omega
  have hs := Finset.sum_filter_add_sum_filter_not (Finset.range (n+1))
    (fun j => j ≤ cutoff n) (fun j => divisorTerm K n j h)
  rw [he] at hs
  simpa only [not_le] using hs.symm

def mobiusDegreeSum (n : ℕ) : ℝ := (monics K n).sum (mobius K)

theorem monics_zero_eq_one : monics K 0 = {1} := by
  classical
  ext f
  rw [mem_monics_iff,Finset.mem_singleton]
  constructor
  · rintro ⟨hm,hd⟩
    obtain ⟨a,ha⟩ := Polynomial.natDegree_eq_zero.mp hd
    rw [← ha] at hm ⊢
    have h : a = 1 := by simpa [Polynomial.Monic] using hm
    simp [h]
  · rintro rfl
    simp

theorem mobiusDegree_zero : mobiusDegreeSum K 0 = 1 := by
  classical
  unfold mobiusDegreeSum
  rw [monics_zero_eq_one K,Finset.sum_singleton]
  have hD : primeDivisors K (1 : Polynomial K) = ∅ := by
    rw [← factorSupport_eq_primeDivisors K _ one_ne_zero]
    simp [factorSupport]
  simp [mobius,hD]

/-- Coefficient identity of 1/zeta over the actual monic divisors. -/
theorem mobius_degree_convolution (n : ℕ) :
    (∑ j ∈ Finset.range (n+1), mobiusDegreeSum K j * fieldSize K ^ (n-j)) =
      if n = 0 then 1 else 0 := by
  classical
  have h := divisor_sum_reindex K n (mobius K) (fun _ => 1)
  have hl : (∑ f ∈ monics K n, (monicDivisors K f).sum (mobius K) * (1 : ℝ)) =
      if n = 0 then 1 else 0 := by
    by_cases hn : n = 0
    · subst n
      rw [monics_zero_eq_one K,Finset.sum_singleton,mul_one,
        mobius_divisor_sum K 1 Polynomial.monic_one]
      simp
    · rw [if_neg hn]
      apply Finset.sum_eq_zero
      intro f hf
      have hm := (mem_monics_iff K n f).mp hf
      have hne : f ≠ 1 := by
        intro he
        have hd := hm.2
        rw [he,Polynomial.natDegree_one] at hd
        exact hn hd.symm
      rw [mul_one,mobius_divisor_sum K f hm.1,if_neg hne]
  have hr : (∑ j ∈ Finset.range (n+1), ∑ C ∈ monics K j,
        mobius K C * ∑ B ∈ monics K (n-j), (1 : ℝ)) =
      ∑ j ∈ Finset.range (n+1), mobiusDegreeSum K j * fieldSize K ^ (n-j) := by
    apply Finset.sum_congr rfl
    intro j _
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one,monics_card,Nat.cast_pow,
      mobiusDegreeSum,fieldSize,Finset.sum_mul]
  rw [hl,hr] at h
  exact h.symm

#print axioms sum_divisors_by_degree
#print axioms monic_divisor_reindex
#print axioms divisor_sum_reindex
#print axioms mobius_divisor_sum
#print axioms correlation_divisor_sum
#print axioms correlation_split
#print axioms monics_zero_eq_one
#print axioms mobiusDegree_zero
#print axioms mobius_degree_convolution

end
end TwinGoldFqt
