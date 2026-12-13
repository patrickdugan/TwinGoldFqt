import TwinGoldFqt.MeanTail

/-! The affine Diophantine parametrization used in both long-divisor
cases. The degree-j C variable has one unique degree-(j-k) W variable.
The secondary Z variable is then forced by Q Z - B C = h. -/
namespace TwinGoldFqt
noncomputable section
attribute [local instance] Classical.propDecidable
variable (K : Type*) [Field K] [Fintype K]

theorem long_base_solution (B Q h : Polynomial K) (hm : Q.Monic)
    (hc : IsCoprime B Q) :
    ∃ u v : Polynomial K, u ∈ residues K Q.natDegree ∧ Q*v-B*u=h := by
  obtain ⟨x,y,hxy⟩ := hc
  let u := (-h*x) %ₘ Q
  have hu := residue_remainder_mem K Q (-h*x) hm
  have hd := remainder_congr K Q (-h*x) hm
  obtain ⟨w,hw⟩ := hd
  refine ⟨u,h*y-B*w,hu,?_⟩
  change -h*x-u=Q*w at hw
  linear_combination h*hxy + B*hw

theorem long_affine_cancel (B Q C Z u v h : Polynomial K)
    (hQ : Q ≠ 0) (hc : IsCoprime B Q)
    (h0 : Q*v-B*u=h) (h1 : Q*Z-B*C=h) :
    ∃! W : Polynomial K, C=u+Q*W ∧ Z=v+B*W := by
  obtain ⟨x,y,hxy⟩ := hc
  let W := x*(Z-v)+y*(C-u)
  have hd : Q*(Z-v)=B*(C-u) := by linear_combination h1-h0
  have hC : C=u+Q*W := by
    dsimp [W]
    linear_combination -(C-u)*hxy-x*hd
  have hZ : Z=v+B*W := by
    dsimp [W]
    linear_combination -(Z-v)*hxy+y*hd
  refine ⟨W,⟨hC,hZ⟩,?_⟩
  intro W' hW
  apply mul_left_cancel₀ hQ
  linear_combination hC-hW.1

/-- Actual degree restrictions, with the constant-Q edge case allowed. -/
theorem residue_degree_lt_of_lt (k j : ℕ) (u : Polynomial K)
    (hu : u ∈ residues K k) (hkj : k < j) : u.natDegree < j := by
  have hdeg : u.degree < (k : WithBot ℕ) :=
    (Polynomial.degree_lt_iff_coeff_zero u k).mpr ((mem_residues_iff K k u).mp hu)
  by_cases hz : u=0
  · simp [hz]; omega
  · rw [Polynomial.degree_eq_natDegree hz] at hdeg
    have hk : u.natDegree < k := by exact_mod_cast hdeg
    omega

theorem long_affine_monic (j k : ℕ) (Q u W : Polynomial K)
    (hQ : Q ∈ monics K k) (hu : u ∈ residues K k)
    (hkj : k < j) (hW : W ∈ monics K (j-k)) :
    u+Q*W ∈ monics K j := by
  have hm := monic_mul_mem K k (j-k) Q W hQ hW
  rw [Nat.add_sub_of_le hkj.le] at hm
  simpa only [add_comm] using monic_shift K j (Q*W) u hm
    (residue_degree_lt_of_lt K k j u hu hkj)

theorem long_affine_monic_inverse (j k : ℕ) (Q u W C : Polynomial K)
    (hQ : Q ∈ monics K k) (hu : u ∈ residues K k)
    (hkj : k < j) (hC : C ∈ monics K j)
    (he : C=u+Q*W) :
    W ∈ monics K (j-k) := by
  have hm := monic_shift_back K j C u hC (residue_degree_lt_of_lt K k j u hu hkj)
  obtain ⟨hq,hdeg⟩ := (mem_monics_iff K k Q).mp hQ
  have h := monic_factor_mem K j (C-u) Q W hm hq (by linear_combination he)
  rwa [hdeg] at h

/-- For a fixed coprime B,Q, the exact C-congruence sum becomes a
degree-(j-k) W sum. Further coprimality filters and Möbius weights
can be encoded in w without changing the bijection. -/
theorem long_congruence_reindex (j k : ℕ) (B Q h u v : Polynomial K)
    (hQ : Q ∈ monics K k) (hu : u ∈ residues K k)
    (hc : IsCoprime B Q) (hkj : k < j)
    (h0 : Q*v-B*u=h) (w : Polynomial K → ℝ) :
    ((monics K j).filter (fun C => Q ∣ h+B*C)).sum w =
      (monics K (j-k)).sum (fun W => w (u+Q*W)) := by
  classical
  have hq := ((mem_monics_iff K k Q).mp hQ).1.ne_zero
  symm
  apply Finset.sum_bij (fun W _ => u+Q*W)
  · intro W hW
    refine Finset.mem_filter.mpr ⟨long_affine_monic K j k Q u W hQ hu hkj hW,?_⟩
    exact ⟨v+B*W,by linear_combination -h0⟩
  · intro W _ W' _ he
    exact mul_left_cancel₀ hq (add_left_cancel he)
  · intro C hC
    obtain ⟨hm,hd⟩ := Finset.mem_filter.mp hC
    obtain ⟨Z,hZ⟩ := hd
    have h1 : Q*Z-B*C=h := by linear_combination -hZ
    obtain ⟨W,hW,_⟩ := long_affine_cancel K B Q C Z u v h hq hc h0 h1
    exact ⟨W,long_affine_monic_inverse K j k Q u W C hQ hu hkj hm hW.1,hW.1.symm⟩
  · intros
    rfl

#print axioms long_base_solution
#print axioms long_affine_cancel
#print axioms residue_degree_lt_of_lt
#print axioms long_affine_monic
#print axioms long_affine_monic_inverse
#print axioms long_congruence_reindex
/-- The coprimality restrictions used before choosing the affine
base point (pp. 4–5). In particular no additional restriction on Q
is lost when a term has a monic factorization of h+B*C. -/
theorem long_pair_coprime (B C Q Z h : Polynomial K)
    (hB : IsCoprime B h) (hC : IsCoprime C h)
    (he : h+B*C=Q*Z) :
    IsCoprime Q h ∧ IsCoprime B Q := by
  have hBC : IsCoprime (B*C) h := IsCoprime.mul_left_iff.mpr ⟨hB,hC⟩
  obtain ⟨x,y,hxy⟩ := hBC
  obtain ⟨a,b,hab⟩ := hB
  constructor
  · refine ⟨x*Z,y-x,?_⟩
    linear_combination hxy-x*he
  · refine ⟨a-b*C,b*Z,?_⟩
    linear_combination hab-b*he


/-- Exact weighted factorization sum for a fixed monic divisor.
This eliminates the complementary factor rather than assuming
its existence or degree. -/
theorem monic_factor_constant_sum (n k : ℕ) (N Q : Polynomial K)
    (hN : N ∈ monics K n) (hQ : Q ∈ monics K k) (a : ℝ) :
    (∑ Z ∈ monics K (n-k), if N=Q*Z then a else 0) =
    if Q ∣ N then a else 0 := by
  classical
  obtain ⟨hm,hd⟩ := (mem_monics_iff K k Q).mp hQ
  by_cases hdiv : Q ∣ N
  · obtain ⟨Z,hZ⟩ := hdiv
    have hz := monic_factor_mem K n N Q Z hN hm hZ
    rw [hd] at hz
    rw [if_pos (show Q ∣ N from ⟨Z,hZ⟩),Finset.sum_eq_single Z]
    · rw [if_pos hZ]
    · intro Z' _ hne
      exact if_neg (fun he => hne (mul_left_cancel₀ hm.ne_zero (he.symm.trans hZ)))
    · intro hn
      exact (hn hz).elim
  · rw [if_neg hdiv]
    apply Finset.sum_eq_zero
    intro Z _
    exact if_neg (fun he => hdiv ⟨Z,he⟩)

/-- The high-degree divisor L=Z is exchanged for the smaller
monic factor Q. Both sums use actual polynomial divisibility. -/
theorem complementary_divisor_sum (n k : ℕ) (N : Polynomial K)
    (hN : N ∈ monics K n) (hk : k ≤ n) (w : Polynomial K → ℝ) :
    (∑ Z ∈ monics K (n-k), if Z ∣ N then w Z else 0) =
    ∑ Q ∈ monics K k, ∑ Z ∈ monics K (n-k),
      if N=Q*Z then w Z else 0 := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro Z hZ
  have he := monic_factor_constant_sum K n (n-k) N Z hN hZ (w Z)
  rw [show n-(n-k)=k by omega] at he
  simpa only [mul_comm] using he.symm

/-- First and second divisor cases share this exact affine reindex.
For the first take w(C,Z) = mu(C) with the C-coprimality indicator;
for the second multiply that weight by mu(Z). No trace estimate
or existence of a LongBlock is assumed. -/
theorem long_double_sum_reindex (n j k : ℕ) (B Q h u v : Polynomial K)
    (hB : B ∈ monics K (n-j)) (hQ : Q ∈ monics K k)
    (hu : u ∈ residues K k) (hc : IsCoprime B Q)
    (hj : j ≤ n) (hkj : k < j) (hh : h.natDegree < n)
    (h0 : Q*v-B*u=h) (w : Polynomial K → Polynomial K → ℝ) :
    (∑ C ∈ monics K j, ∑ Z ∈ monics K (n-k),
      if h+B*C=Q*Z then w C Z else 0) =
    ∑ W ∈ monics K (j-k), w (u+Q*W) (v+B*W) := by
  classical
  let g : Polynomial K → ℝ := fun C =>
    ∑ Z ∈ monics K (n-k), if h+B*C=Q*Z then w C Z else 0
  change (monics K j).sum g = _
  have hf : (monics K j).sum g =
      ((monics K j).filter (fun C => Q ∣ h+B*C)).sum g := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro C _
    by_cases hd : Q ∣ h+B*C
    · rw [if_pos hd]
    · rw [if_neg hd]
      dsimp [g]
      apply Finset.sum_eq_zero
      intro Z _
      exact if_neg (fun he => hd ⟨Z,he⟩)
  rw [hf,long_congruence_reindex K j k B Q h u v hQ hu hc hkj h0 g]
  apply Finset.sum_congr rfl
  intro W hW
  have hC := long_affine_monic K j k Q u W hQ hu hkj hW
  have hN := monic_mul_mem K (n-j) j B (u+Q*W) hB hC
  rw [Nat.sub_add_cancel hj] at hN
  have hNm : h+B*(u+Q*W) ∈ monics K n := by
    simpa only [add_comm] using monic_shift K n (B*(u+Q*W)) h hN hh
  have he : h+B*(u+Q*W)=Q*(v+B*W) := by
    linear_combination -h0
  obtain ⟨hm,hd⟩ := (mem_monics_iff K k Q).mp hQ
  have hZ := monic_factor_mem K n _ Q _ hNm hm he
  rw [hd] at hZ
  dsimp [g]
  rw [Finset.sum_eq_single (v+B*W)]
  · rw [if_pos he]
  · intro Z _ hne
    apply if_neg
    intro hz
    exact hne (mul_left_cancel₀ hm.ne_zero (hz.symm.trans he))
  · intro hn
    exact (hn hZ).elim

/-- The exact numerical range for the W-degree on both sides of
the degree-half split. The cutoff is the manuscript's 101/200. -/
theorem long_case_degree (n j k : ℕ) (hj : j ≤ n)
    (hcut : cutoff n < j) (hk : k ≤ n/2) :
    k < j ∧ n < 200*(j-k) ∧ j-k ≤ n := by
  unfold cutoff at hcut
  omega

#print axioms long_pair_coprime
#print axioms monic_factor_constant_sum
#print axioms complementary_divisor_sum
#print axioms long_double_sum_reindex
#print axioms long_case_degree

/-- The second Möbius-logarithm expansion with the exact split on
the degree l of the original divisor L. In the lower branch Q=L;
in the upper branch Z=L and Q is the complementary divisor.
Both branches have k ≤ n/2 and the upper branch has k < n/2
in the real-degree sense (2*k < n). -/
theorem second_mangoldt_two_cases (n : ℕ) (N : Polynomial K)
    (hN : N ∈ monics K n) :
    vonMangoldt K N = -(∑ l ∈ Finset.range (n+1),
      if l ≤ n/2 then
        ∑ Q ∈ monics K l, ∑ Z ∈ monics K (n-l),
          if N=Q*Z then mobius K Q * (l : ℝ) else 0
      else
        ∑ Q ∈ monics K (n-l), ∑ Z ∈ monics K l,
          if N=Q*Z then mobius K Z * (l : ℝ) else 0) := by
  classical
  rw [mobius_log_identity K N ((mem_monics_iff K n N).mp hN).1,
    sum_divisors_by_degree K n N hN]
  congr 1
  apply Finset.sum_congr rfl
  intro l hl
  have hln : l ≤ n := by have := Finset.mem_range.mp hl; omega
  have hdeg : (∑ L ∈ monics K l, if L ∣ N then
      mobius K L * (L.natDegree : ℝ) else 0) =
      ∑ L ∈ monics K l, if L ∣ N then mobius K L * (l : ℝ) else 0 := by
    apply Finset.sum_congr rfl
    intro L hL
    rw [((mem_monics_iff K l L).mp hL).2]
  rw [hdeg]
  by_cases hlow : l ≤ n/2
  · rw [if_pos hlow]
    apply Finset.sum_congr rfl
    intro Q hQ
    exact (monic_factor_constant_sum K n l N Q hN hQ
      (mobius K Q * (l : ℝ))).symm
  · rw [if_neg hlow]
    have he := complementary_divisor_sum K n (n-l) N hN
      (by omega) (fun Z => mobius K Z * (l : ℝ))
    simpa only [show n-(n-l)=l by omega] using he

#print axioms second_mangoldt_two_cases


/-- Exchange the outer C,B,Q sums at fixed degrees. The two Q
coprimality conditions follow from the actual factor equation.
Arbitrary weights cover both branches of the second divisor sum. -/
theorem long_factor_exchange (n j k : ℕ) (h : Polynomial K)
    (w : Polynomial K → Polynomial K → Polynomial K → Polynomial K → ℝ) :
    (∑ C ∈ coprimeMonics K j h, ∑ B ∈ coprimeMonics K (n-j) h,
      ∑ Q ∈ monics K k, ∑ Z ∈ monics K (n-k),
        if h+B*C=Q*Z then w B Q C Z else 0) =
    ∑ B ∈ coprimeMonics K (n-j) h,
      ∑ Q ∈ (monics K k).filter (fun Q => IsCoprime Q h ∧ IsCoprime B Q),
      ∑ C ∈ coprimeMonics K j h, ∑ Z ∈ monics K (n-k),
        if h+B*C=Q*Z then w B Q C Z else 0 := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro B hB
  rw [Finset.sum_comm,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro Q _
  by_cases hq : IsCoprime Q h ∧ IsCoprime B Q
  · rw [if_pos hq]
  · rw [if_neg hq]
    apply Finset.sum_eq_zero
    intro C hC
    apply Finset.sum_eq_zero
    intro Z _
    apply if_neg
    intro he
    exact hq (long_pair_coprime K B C Q Z h
      (Finset.mem_filter.mp hB).2 (Finset.mem_filter.mp hC).2 he)

/-- Carry the actual C-coprimality restriction into the W weight. -/
theorem long_coprime_affine_sum (n j k : ℕ) (B Q h u v : Polynomial K)
    (hB : B ∈ monics K (n-j)) (hQ : Q ∈ monics K k)
    (hu : u ∈ residues K k) (hc : IsCoprime B Q)
    (hj : j ≤ n) (hkj : k < j) (hh : h.natDegree < n)
    (h0 : Q*v-B*u=h) (w : Polynomial K → Polynomial K → ℝ) :
    (∑ C ∈ coprimeMonics K j h, ∑ Z ∈ monics K (n-k),
      if h+B*C=Q*Z then w C Z else 0) =
    ∑ W ∈ monics K (j-k),
      if IsCoprime (u+Q*W) h then w (u+Q*W) (v+B*W) else 0 := by
  classical
  unfold coprimeMonics
  rw [Finset.sum_filter]
  calc
    _ = ∑ C ∈ monics K j, ∑ Z ∈ monics K (n-k),
        if h+B*C=Q*Z then (if IsCoprime C h then w C Z else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro C _
      by_cases hC : IsCoprime C h
      · rw [if_pos hC]
        apply Finset.sum_congr rfl
        intro Z _
        rw [if_pos hC]
      · rw [if_neg hC]
        symm
        apply Finset.sum_eq_zero
        intro Z _
        simp [hC]
    _ = _ := long_double_sum_reindex K n j k B Q h u v hB hQ hu hc hj hkj hh h0
      (fun C Z => if IsCoprime C h then w C Z else 0)

#print axioms long_factor_exchange
#print axioms long_coprime_affine_sum

end
end TwinGoldFqt
