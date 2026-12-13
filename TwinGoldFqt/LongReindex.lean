import TwinGoldFqt.MeanTail
import TwinGoldFqt.DerivativeFibers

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

/-- Index the smaller factor by the original second-divisor degree l.
The midpoint occurs exactly once, in the lower branch. -/
def longSmallDegree (n l : ℕ) : ℕ :=
  if l ≤ n/2 then l else n-l

def longSecondWeight (n l : ℕ) (Q Z : Polynomial K) : ℝ :=
  if l ≤ n/2 then mobius K Q else mobius K Z

theorem longSmallDegree_le (n l : ℕ) (hl : l ≤ n) :
    longSmallDegree n l ≤ n/2 := by
  unfold longSmallDegree
  split_ifs <;> omega

theorem second_mangoldt_compact (n : ℕ) (N : Polynomial K)
    (hN : N ∈ monics K n) :
    vonMangoldt K N = -(∑ l ∈ Finset.range (n+1),
      (l : ℝ) * ∑ Q ∈ monics K (longSmallDegree n l),
        ∑ Z ∈ monics K (n-longSmallDegree n l),
          if N=Q*Z then longSecondWeight K n l Q Z else 0) := by
  classical
  rw [second_mangoldt_two_cases K n N hN]
  congr 1
  apply Finset.sum_congr rfl
  intro l hl
  have hln : l ≤ n := by have := Finset.mem_range.mp hl; omega
  by_cases hlow : l ≤ n/2
  · simp only [longSmallDegree,longSecondWeight,if_pos hlow,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro Q _
    apply Finset.sum_congr rfl
    intro Z _
    split_ifs <;> ring
  · simp only [longSmallDegree,longSecondWeight,if_neg hlow,
      show n-(n-l)=l by omega,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro Q _
    apply Finset.sum_congr rfl
    intro Z _
    split_ifs <;> ring

/-- The signed double Mobius expansion of the actual divisorTerm,
including the original j*l coefficient. No trace data are used. -/
theorem divisorTerm_factor_blocks (n j : ℕ) (h : Polynomial K)
    (hj : j ≤ n) (hh : h.natDegree < n) :
    divisorTerm K n j h =
      ∑ l ∈ Finset.range (n+1), (j : ℝ) * (l : ℝ) *
        ∑ B ∈ coprimeMonics K (n-j) h,
          ∑ Q ∈ (monics K (longSmallDegree n l)).filter
            (fun Q => IsCoprime Q h ∧ IsCoprime B Q),
            ∑ C ∈ coprimeMonics K j h,
              ∑ Z ∈ monics K (n-longSmallDegree n l),
                if h+B*C=Q*Z then mobius K C * longSecondWeight K n l Q Z else 0 := by
  classical
  let w := fun (l : ℕ) (C B : Polynomial K) =>
    ∑ Q ∈ monics K (longSmallDegree n l),
      ∑ Z ∈ monics K (n-longSmallDegree n l),
        if h+B*C=Q*Z then longSecondWeight K n l Q Z else 0
  have hm : ∀ C ∈ coprimeMonics K j h, ∀ B ∈ coprimeMonics K (n-j) h,
      vonMangoldt K (h+C*B) = -(∑ l ∈ Finset.range (n+1), (l : ℝ) * w l C B) := by
    intro C hC B hB
    have hprod := monic_mul_mem K j (n-j) C B
      (Finset.mem_filter.mp hC).1 (Finset.mem_filter.mp hB).1
    rw [Nat.add_sub_of_le hj] at hprod
    have hN : h+C*B ∈ monics K n := by
      simpa only [add_comm] using monic_shift K n (C*B) h hprod hh
    simpa only [w,mul_comm B C] using second_mangoldt_compact K n (h+C*B) hN
  unfold divisorTerm
  calc
    _ = -(j : ℝ) * ∑ C ∈ coprimeMonics K j h, mobius K C *
        ∑ B ∈ coprimeMonics K (n-j) h,
          -(∑ l ∈ Finset.range (n+1), (l : ℝ) * w l C B) := by
      congr 1
      apply Finset.sum_congr rfl
      intro C hC
      congr 1
      exact Finset.sum_congr rfl (hm C hC)
    _ = (j : ℝ) * ∑ C ∈ coprimeMonics K j h,
        ∑ B ∈ coprimeMonics K (n-j) h, ∑ l ∈ Finset.range (n+1),
          (l : ℝ) * (mobius K C * w l C B) := by
      simp only [Finset.sum_neg_distrib,mul_neg,neg_mul,neg_neg,Finset.mul_sum,
        mul_assoc,mul_left_comm,mul_comm]
    _ = (j : ℝ) * ∑ C ∈ coprimeMonics K j h,
        ∑ l ∈ Finset.range (n+1), ∑ B ∈ coprimeMonics K (n-j) h,
          (l : ℝ) * (mobius K C * w l C B) := by
      congr 1
      apply Finset.sum_congr rfl
      intro C _
      exact Finset.sum_comm
    _ = (j : ℝ) * ∑ l ∈ Finset.range (n+1),
        ∑ C ∈ coprimeMonics K j h, ∑ B ∈ coprimeMonics K (n-j) h,
          (l : ℝ) * (mobius K C * w l C B) := by
      congr 1
      exact Finset.sum_comm
    _ = ∑ l ∈ Finset.range (n+1), (j : ℝ) * (l : ℝ) *
        ∑ C ∈ coprimeMonics K j h, ∑ B ∈ coprimeMonics K (n-j) h,
          ∑ Q ∈ monics K (longSmallDegree n l),
            ∑ Z ∈ monics K (n-longSmallDegree n l),
              if h+B*C=Q*Z then mobius K C * longSecondWeight K n l Q Z else 0 := by
      simp only [w,Finset.mul_sum,mul_ite,mul_zero,mul_assoc,mul_left_comm,mul_comm]
      simp only [mul_ite,ite_mul,mul_zero,zero_mul]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro l _
      rw [long_factor_exchange K n j (longSmallDegree n l) h
        (fun _ Q C Z => mobius K C * longSecondWeight K n l Q Z)]

/-- A total choice of the affine base point; the fallback branch
is unreachable on the actual eligible B,Q pairs. -/
def longBasePoint (B Q h : Polynomial K) : Polynomial K × Polynomial K := by
  classical
  exact if H : ∃ u v : Polynomial K, u ∈ residues K Q.natDegree ∧ Q*v-B*u=h then
    (Classical.choose H, Classical.choose (Classical.choose_spec H))
  else (0,0)

theorem longBasePoint_spec (B Q h : Polynomial K) (hm : Q.Monic)
    (hc : IsCoprime B Q) :
    (longBasePoint K B Q h).1 ∈ residues K Q.natDegree ∧
      Q*(longBasePoint K B Q h).2-B*(longBasePoint K B Q h).1=h := by
  classical
  have H := long_base_solution K B Q h hm hc
  unfold longBasePoint
  rw [dif_pos H]
  exact Classical.choose_spec (Classical.choose_spec H)

def longAffineWeight (n l : ℕ) (h B Q W : Polynomial K) : ℝ :=
  let u := (longBasePoint K B Q h).1
  let v := (longBasePoint K B Q h).2
  if IsCoprime (u+Q*W) h then
    mobius K (u+Q*W) * longSecondWeight K n l Q (v+B*W)
  else 0

/-- Every summand uses the actual affine polynomial and the
correct branch's second Mobius weight. -/
theorem longAffineWeight_abs (n l : ℕ) (h B Q W : Polynomial K) :
    |longAffineWeight K n l h B Q W| ≤ 1 := by
  classical
  unfold longAffineWeight
  dsimp only
  split_ifs with hc
  · rw [abs_mul]
    have h₁ := mobius_abs_le_one K ((longBasePoint K B Q h).1+Q*W)
    have h₂ : |longSecondWeight K n l Q ((longBasePoint K B Q h).2+B*W)| ≤ 1 := by
      unfold longSecondWeight
      split_ifs <;> exact mobius_abs_le_one K _
    calc
      _ ≤ 1 * 1 := mul_le_mul h₁ h₂ (abs_nonneg _) (by norm_num)
      _ = _ := by norm_num
  · simp

/-- The actual long part as a finite sum over j,l,B,Q and the
normalized derivative fibers of monic W. Only geometric analysis
of these specific weights remains at the fiber interface. -/
theorem longPart_actual_fibers (p n : ℕ) [CharP K p] (h : Polynomial K)
    (hh : h.natDegree < n) :
    longPart K n h =
      ∑ j ∈ (Finset.range (n+1)).filter (fun j => cutoff n < j),
        ∑ l ∈ Finset.range (n+1), (j : ℝ) * (l : ℝ) *
          ∑ B ∈ coprimeMonics K (n-j) h,
            ∑ Q ∈ (monics K (longSmallDegree n l)).filter
              (fun Q => IsCoprime Q h ∧ IsCoprime B Q),
              fieldSize K ^ fiberDim p (j-longSmallDegree n l) *
                ∑ r ∈ derivativeValues K (j-longSmallDegree n l),
                  (derivativeFiber K (j-longSmallDegree n l) r).sum
                    (longAffineWeight K n l h B Q) /
                    fieldSize K ^ fiberDim p (j-longSmallDegree n l) := by
  classical
  unfold longPart
  apply Finset.sum_congr rfl
  intro j hj
  obtain ⟨hjr,hcut⟩ := Finset.mem_filter.mp hj
  have hjn : j ≤ n := by have := Finset.mem_range.mp hjr; omega
  rw [divisorTerm_factor_blocks K n j h hjn hh]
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
  have hb := longBasePoint_spec K B Q h hm hBQ
  rw [hd] at hb
  rw [long_coprime_affine_sum K n j k B Q h
    (longBasePoint K B Q h).1 (longBasePoint K B Q h).2
    (Finset.mem_filter.mp hB).1 hQm hb.1 hBQ hjn hkj hh hb.2
    (fun C Z => mobius K C * longSecondWeight K n l Q Z)]
  change (monics K (j-k)).sum (longAffineWeight K n l h B Q) = _
  exact derivative_normalized_partition K p (j-k) (longAffineWeight K n l h B Q)

#print axioms longSmallDegree_le
#print axioms second_mangoldt_compact
#print axioms divisorTerm_factor_blocks
#print axioms longBasePoint_spec
#print axioms longAffineWeight_abs
#print axioms longPart_actual_fibers

/-- The exact eligible B,Q indexing set, with the three source
coprimality restrictions and no further deletions. -/
def longEligiblePairs (n j k : ℕ) (h : Polynomial K) :
    Finset (Polynomial K × Polynomial K) := by
  classical
  exact ((monics K (n-j)).product (monics K k)).filter (fun bq =>
    IsCoprime bq.1 h ∧ IsCoprime bq.2 h ∧ IsCoprime bq.1 bq.2)

theorem longEligiblePairs_card (n j k : ℕ) (h : Polynomial K)
    (hj : j ≤ n) (hk : k ≤ j) :
    (longEligiblePairs K n j k h).card ≤ Fintype.card K ^ (n-(j-k)) := by
  classical
  unfold longEligiblePairs
  calc
    _ ≤ ((monics K (n-j)).product (monics K k)).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    _ = _ := by
      rw [Finset.product_eq_sprod,Finset.card_product,monics_card,monics_card,← pow_add]
      congr 1
      omega

/-- The (j,l) index set includes zero coefficients and the
midpoint only once, and has at most 2*n^2 blocks. -/
def longDegreeIndices (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (n+1)).filter (fun j => cutoff n < j)).product
    (Finset.range (n+1))

theorem longDegreeIndices_card (n : ℕ) (hn : 0 < n) :
    (longDegreeIndices n).card ≤ 2*n^2 := by
  classical
  unfold longDegreeIndices
  rw [Finset.product_eq_sprod,Finset.card_product,Finset.card_range]
  have hs : ((Finset.range (n+1)).filter (fun j => cutoff n < j)) ⊆
      (Finset.range (n+1)).erase 0 := by
    intro j hj
    obtain ⟨hr,hj⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_erase.mpr ⟨by omega,hr⟩
  have hc := Finset.card_le_card hs
  rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega : 0 < n+1)),
    Finset.card_range] at hc
  calc
    _ ≤ n*(n+1) := Nat.mul_le_mul_right _ (by omega)
    _ ≤ n*(2*n) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

theorem longDegreeIndices_weight (n j l : ℕ)
    (hj : j ≤ n) (hl : l ≤ n) :
    |(j : ℝ) * (l : ℝ)| ≤ (n : ℝ)^2 := by
  rw [abs_of_nonneg (by positivity)]
  calc
    _ ≤ (n : ℝ) * (n : ℝ) :=
      mul_le_mul (by exact_mod_cast hj) (by exact_mod_cast hl) (by positivity) (by positivity)
    _ = _ := by ring

#print axioms longEligiblePairs_card
#print axioms longDegreeIndices_card
#print axioms longDegreeIndices_weight


/-- Canonical finite enumeration, including empty index sets. -/
def longEnum {α : Type*} (s : Finset α) : Fin s.card ≃ ↥s :=
  s.equivFin.symm

theorem longEnum_sum {α : Type*} (s : Finset α) (w : α → ℝ) :
    (∑ i : Fin s.card, w (longEnum s i).val) = s.sum w := by
  classical
  apply Finset.sum_bij (fun i _ => (longEnum s i).val)
  · intro i _
    exact (longEnum s i).property
  · intro i _ j _ he
    exact (longEnum s).injective (Subtype.ext he)
  · intro x hx
    refine ⟨(longEnum s).symm ⟨x,hx⟩,Finset.mem_univ _,?_⟩
    exact congrArg Subtype.val ((longEnum s).apply_symm_apply ⟨x,hx⟩)
  · intros
    rfl

/-- Flatten the eligible pairs without introducing or deleting a term. -/
theorem longEligiblePairs_sum (n j k : ℕ) (h : Polynomial K)
    (w : Polynomial K → Polynomial K → ℝ) :
    (longEligiblePairs K n j k h).sum (fun bq => w bq.1 bq.2) =
      ∑ B ∈ coprimeMonics K (n-j) h,
        ∑ Q ∈ (monics K k).filter (fun Q => IsCoprime Q h ∧ IsCoprime B Q),
          w B Q := by
  classical
  unfold longEligiblePairs coprimeMonics
  rw [Finset.sum_filter,Finset.product_eq_sprod,Finset.sum_product]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro B _
  by_cases hb : IsCoprime B h
  · rw [if_pos hb,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro Q _
    simp only [hb,true_and]
  · rw [if_neg hb]
    apply Finset.sum_eq_zero
    intro Q _
    simp [hb]

/-- Local data for the particular normalized polynomial sum.
The dimension and number of derivatives are derived below.
Trace comparison, local mean and squarefree-degree distribution
are still mathematical inputs; this structure asserts no W-sum bound. -/
structure ActualLongFiberData (p n d : ℕ) (A : ℝ)
    (w : Polynomial K → ℝ) where
  degreeA : Polynomial K → ℕ
  conductor : Polynomial K → ℕ
  traceA : Polynomial K → ℕ → ℝ
  traceB : Polynomial K → ℕ → ℝ
  degreeBound : ∀ r ∈ derivativeValues K d, degreeA r ≤ 2*n
  conductorBound : ∀ r ∈ derivativeValues K d, conductor r ≤ 3*n
  traceMatch : ∀ r ∈ derivativeValues K d, ∀ i ∈ Finset.range (conductor r+1),
    i < fiberDim p d-1 → traceA r i = traceB r i
  weightA : ∀ r ∈ derivativeValues K d, ∀ i ∈ Finset.range (conductor r+1),
    |traceA r i| ≤ (Nat.choose (conductor r) i : ℝ)*(1/Real.sqrt (fieldSize K))^i
  weightB : ∀ r ∈ derivativeValues K d, ∀ i ∈ Finset.range (conductor r+1),
    |traceB r i| ≤ (Nat.choose (conductor r) i : ℝ)*(1/Real.sqrt (fieldSize K))^i
  localMean : ∀ r ∈ derivativeValues K d,
    |(Finset.range (conductor r+1)).sum (traceB r)| ≤
      qpow (fieldSize K) (-(degreeA r : ℝ))
  degreeCount : ∀ k ≤ 2*n,
    (((derivativeValues K d).filter (fun r => degreeA r = k)).card : ℝ) ≤
      A*qpow (fieldSize K) ((d : ℝ)/2+(n : ℝ)/4800+(k : ℝ))
  normalized : ∀ r ∈ derivativeValues K d,
    (Finset.range (conductor r+1)).sum (traceA r) =
      (derivativeFiber K d r).sum w / fieldSize K ^ fiberDim p d

def actualLongFiberPacket (p n d : ℕ) (A : ℝ)
    (w : Polynomial K → ℝ) (D : ActualLongFiberData K p n d A w) :
    LongFiberPacket where
  t := fiberDim p d
  count := (derivativeValues K d).card
  degreeA i := D.degreeA (longEnum (derivativeValues K d) i).val
  conductor i := D.conductor (longEnum (derivativeValues K d) i).val
  traceA i := D.traceA (longEnum (derivativeValues K d) i).val
  traceB i := D.traceB (longEnum (derivativeValues K d) i).val

theorem actualLongFiberPacket_value (p n d : ℕ) (A : ℝ)
    (w : Polynomial K → ℝ) (D : ActualLongFiberData K p n d A w) :
    (actualLongFiberPacket K p n d A w D).value (fieldSize K) =
      fieldSize K ^ fiberDim p d * ∑ r ∈ derivativeValues K d,
        (derivativeFiber K d r).sum w / fieldSize K ^ fiberDim p d := by
  classical
  unfold LongFiberPacket.value LongFiberPacket.normalized
  dsimp only [actualLongFiberPacket]
  congr 1
  rw [← longEnum_sum (derivativeValues K d)]
  apply Finset.sum_congr rfl
  intro i _
  exact D.normalized _ (longEnum (derivativeValues K d) i).property

theorem actualLongFiberPacket_valid (p n d : ℕ) [CharP K p]
    (hp : 3 ≤ p) (hd : 0 < d) (A : ℝ) (w : Polynomial K → ℝ)
    (D : ActualLongFiberData K p n d A w) :
    LongFiberValid (fieldSize K) p n d A (actualLongFiberPacket K p n d A w D) := by
  classical
  obtain ⟨ht,htd,hdt,htceil⟩ := fiberDim_bounds p d hp hd
  let e := longEnum (derivativeValues K d)
  refine ⟨ht,htd,hdt,htceil,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change ((derivativeValues K d).card : ℝ) ≤ fieldSize K ^ (d-fiberDim p d)
    rw [derivative_values_card K p d hp]
    simp [fieldSize]
  · intro i
    exact D.degreeBound _ (e i).property
  · intro i
    exact D.conductorBound _ (e i).property
  · intro i
    exact D.traceMatch _ (e i).property
  · intro i
    exact D.weightA _ (e i).property
  · intro i
    exact D.weightB _ (e i).property
  · intro i
    exact D.localMean _ (e i).property
  · intro k hk
    change (((Finset.univ : Finset (Fin (derivativeValues K d).card)).filter
      (fun i => D.degreeA (e i).val = k)).card : ℝ) ≤ _
    have hc : ((Finset.univ : Finset (Fin (derivativeValues K d).card)).filter
        (fun i => D.degreeA (e i).val = k)).card ≤
        ((derivativeValues K d).filter (fun r => D.degreeA r = k)).card := by
      apply Finset.card_le_card_of_injOn (fun i => (e i).val)
      · intro i hi
        exact Finset.mem_filter.mpr ⟨(e i).property,(Finset.mem_filter.mp hi).2⟩
      · intro i _ j _ he
        exact e.injective (Subtype.ext he)
    have hc' : (((Finset.univ : Finset (Fin (derivativeValues K d).card)).filter
        (fun i => D.degreeA (e i).val = k)).card : ℝ) ≤
        ((derivativeValues K d).filter (fun r => D.degreeA r = k)).card := by
      exact_mod_cast hc
    exact hc'.trans (D.degreeCount k hk)

/-- Replace the global existential expansion by actual local data
at each eligible polynomial pair, using the original degree l. -/
def ActualLongInput (p : ℕ) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ n h, admissible K n h →
    ∀ j l, (j,l) ∈ longDegreeIndices n →
    ∀ bq ∈ longEligiblePairs K n j (longSmallDegree n l) h,
      Nonempty (ActualLongFiberData K p n (j-longSmallDegree n l) A
        (longAffineWeight K n l h bq.1 bq.2))

/-- Construct all block records from the actual eligible indices.
Only the per-derivative data remain supplied by the caller. -/
theorem longExpansion_of_actual_input (p : ℕ) [CharP K p] (hp : 3 ≤ p)
    (H : ActualLongInput K p) : LongExpansionInput K p := by
  classical
  obtain ⟨A,hA,H⟩ := H
  refine ⟨A,hA,?_⟩
  intro n h hh
  let I := longDegreeIndices n
  let P := fun jl : ↥I => longEligiblePairs K n jl.val.1
    (longSmallDegree n jl.val.2) h
  let D := fun jl : ↥I => jl.val.1-longSmallDegree n jl.val.2
  let F : (jl : ↥I) → ↥(P jl) → LongFiberPacket := fun jl bq =>
    actualLongFiberPacket K p n (D jl) A
      (longAffineWeight K n jl.val.2 h bq.val.1 bq.val.2)
      (Classical.choice (H n h hh jl.val.1 jl.val.2 jl.property bq.val bq.property))
  let B : ↥I → LongBlock := fun jl =>
    { d := D jl
      count := (P jl).card
      weight := fun _ => (jl.val.1 : ℝ)*(jl.val.2 : ℝ)
      fibers := fun i => F jl (longEnum (P jl) i) }
  have hn : 0 < n := by have := hh.2; omega
  refine ⟨I.card,fun i => B (longEnum I i),longDegreeIndices_card n hn,?_,?_⟩
  · intro i
    let jl := longEnum I i
    have hjl := Finset.mem_product.mp jl.property
    have hj := Finset.mem_filter.mp hjl.1
    have hjn : jl.val.1 ≤ n := by have := Finset.mem_range.mp hj.1; omega
    have hln : jl.val.2 ≤ n := by have := Finset.mem_range.mp hjl.2; omega
    have hk := longSmallDegree_le n jl.val.2 hln
    obtain ⟨hkj,hdlow,hdhigh⟩ := long_case_degree n jl.val.1
      (longSmallDegree n jl.val.2) hjn hj.2 hk
    have hd : 0 < D jl := by dsimp [D]; omega
    refine ⟨hdlow,hdhigh,?_,?_,?_⟩
    · change ((P jl).card : ℝ) ≤ fieldSize K ^ (n-D jl)
      unfold fieldSize
      exact_mod_cast longEligiblePairs_card K n jl.val.1
        (longSmallDegree n jl.val.2) h hjn hkj.le
    · intro _
      exact longDegreeIndices_weight n jl.val.1 jl.val.2 hjn hln
    · intro b
      exact actualLongFiberPacket_valid K p n (D jl) hp hd A _ _
  · rw [longPart_actual_fibers K p n h hh.2]
    symm
    -- Use a total arithmetic summand outside the subtype before
    -- dropping the membership witnesses from the two enumerations.
    let g := fun (jl : ℕ × ℕ) (bq : Polynomial K × Polynomial K) =>
      fieldSize K ^ fiberDim p (jl.1-longSmallDegree n jl.2) *
        ∑ r ∈ derivativeValues K (jl.1-longSmallDegree n jl.2),
          (derivativeFiber K (jl.1-longSmallDegree n jl.2) r).sum
            (longAffineWeight K n jl.2 h bq.1 bq.2) /
            fieldSize K ^ fiberDim p (jl.1-longSmallDegree n jl.2)
    let G := fun jl : ℕ × ℕ =>
      (jl.1 : ℝ)*(jl.2 : ℝ) *
        (longEligiblePairs K n jl.1 (longSmallDegree n jl.2) h).sum (g jl)
    calc
      _ = ∑ i : Fin I.card, G (longEnum I i).val := by
        apply Finset.sum_congr rfl
        intro i _
        let jl := longEnum I i
        change (B jl).value (fieldSize K) = G jl.val
        unfold LongBlock.value
        dsimp only [B,G]
        rw [Finset.mul_sum,← longEnum_sum (P jl)]
        apply Finset.sum_congr rfl
        intro b _
        congr 1
        exact actualLongFiberPacket_value K p n (D jl) A _ _
      _ = I.sum G := longEnum_sum I G
      _ = _ := by
        dsimp [I,longDegreeIndices]
        rw [Finset.sum_product]
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro l _
        dsimp only [G]
        exact congrArg (fun x : ℝ => (j : ℝ)*(l : ℝ)*x)
          (longEligiblePairs_sum K n j (longSmallDegree n l) h (fun B Q => g (j,l) (B,Q)))

#print axioms longEnum_sum
#print axioms longEligiblePairs_sum
#print axioms actualLongFiberPacket_value
#print axioms actualLongFiberPacket_valid
#print axioms longExpansion_of_actual_input

end
end TwinGoldFqt
