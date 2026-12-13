import TwinGoldFqt.DivisorAssembly

/-! Arithmetic mean and omitted prime-power weights. -/
namespace TwinGoldFqt
noncomputable section
variable (K : Type*) [Field K] [Fintype K]

theorem mobiusDegree_one : mobiusDegreeSum K 1 = -fieldSize K := by
  have h := mobius_degree_convolution K 1
  norm_num [Finset.sum_range_succ,mobiusDegree_zero] at h
  linarith

theorem mobiusDegree_large (n : ℕ) (hn : 2 ≤ n) : mobiusDegreeSum K n = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hh := mobius_degree_convolution K n
    rw [if_neg (show n ≠ 0 by omega),Finset.sum_range_succ,Nat.sub_self,pow_zero,mul_one] at hh
    have he : (∑ j ∈ Finset.range n, mobiusDegreeSum K j * fieldSize K ^ (n-j)) =
        ∑ j ∈ Finset.range n, (if j = 0 then fieldSize K ^ n
          else if j = 1 then -fieldSize K * fieldSize K ^ (n-1) else 0) := by
      apply Finset.sum_congr rfl
      intro j hj
      by_cases hj0 : j = 0
      · simp [hj0,mobiusDegree_zero]
      · by_cases hj1 : j = 1
        · simp [hj1,mobiusDegree_one]
        · have hj2 : 2 ≤ j := by omega
          simp [hj0,hj1,ih j (Finset.mem_range.mp hj) hj2]
    have hsum : (∑ j ∈ Finset.range n, (if j = 0 then fieldSize K ^ n
          else if j = 1 then -fieldSize K * fieldSize K ^ (n-1) else 0)) = 0 := by
      have heq : ∀ j : ℕ, (if j = 0 then fieldSize K ^ n
          else if j = 1 then -fieldSize K * fieldSize K ^ (n-1) else 0) =
          (if j = 0 then fieldSize K ^ n else 0) +
          (if j = 1 then -fieldSize K * fieldSize K ^ (n-1) else 0) := by
        intro j
        split_ifs <;> simp_all
      simp_rw [heq,Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq',Finset.mem_range,
        if_pos (show 0 < n by omega),if_pos (show 1 < n by omega)]
      have hp : fieldSize K ^ n = fieldSize K ^ (n-1) * fieldSize K := by
        conv_lhs => rw [show n = n-1+1 by omega,pow_succ]
      rw [hp]
      ring
    rw [he,hsum,zero_add] at hh
    exact hh

/-- Exact total von Mangoldt weight, without an Euler-product input. -/
theorem total_vonMangoldt (n : ℕ) (hn : 0 < n) :
    (monics K n).sum (vonMangoldt K) = fieldSize K ^ n := by
  classical
  let w : Polynomial K → ℝ := fun C => -mobius K C * (C.natDegree : ℝ)
  have h := divisor_sum_reindex K n w (fun _ => 1)
  have hl : (∑ f ∈ monics K n, (monicDivisors K f).sum w * (1 : ℝ)) =
      (monics K n).sum (vonMangoldt K) := by
    apply Finset.sum_congr rfl
    intro f hf
    rw [mul_one,mobius_log_identity K f ((mem_monics_iff K n f).mp hf).1]
    simp only [w,neg_mul,Finset.sum_neg_distrib]
  have hr : (∑ j ∈ Finset.range (n+1), ∑ C ∈ monics K j,
        w C * ∑ B ∈ monics K (n-j), (1 : ℝ)) =
      ∑ j ∈ Finset.range (n+1), -(j : ℝ) * mobiusDegreeSum K j * fieldSize K^(n-j) := by
    apply Finset.sum_congr rfl
    intro j _
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one,monics_card,Nat.cast_pow]
    unfold mobiusDegreeSum fieldSize
    rw [Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro C hc
    have hd := ((mem_monics_iff K j C).mp hc).2
    dsimp [w]
    rw [hd]
    ring
  rw [hl,hr] at h
  rw [h]
  have he : ∀ j ∈ Finset.range (n+1),
      -(j : ℝ) * mobiusDegreeSum K j * fieldSize K^(n-j) =
      if j = 1 then fieldSize K ^ n else 0 := by
    intro j hj
    by_cases hj1 : j = 1
    · subst j
      have hp : fieldSize K ^ n = fieldSize K ^ (n-1) * fieldSize K := by
        conv_lhs => rw [show n = n-1+1 by omega,pow_succ]
      rw [if_pos rfl,mobiusDegree_one,hp]
      ring
    · rw [if_neg hj1]
      by_cases hj0 : j = 0
      · simp [hj0]
      · rw [mobiusDegree_large K j (by omega),mul_zero,zero_mul]
  rw [Finset.sum_congr rfl he]
  simp [show 1 < n+1 by omega]

/-- A prime-power base is coprime to h exactly when the power is. -/
theorem coprime_prime_power_iff (P h : Polynomial K) (hi : Irreducible P)
    (e : ℕ) (he : 0 < e) :
    IsCoprime (P^e) h ↔ ¬ P ∣ h := by
  rw [IsCoprime.pow_left_iff he]
  constructor
  · intro hc hd
    exact hi.not_isUnit (hc.isUnit_of_dvd hd)
  · intro hd
    exact (hi.isCoprime_or_dvd h).resolve_right hd

def omittedPrimeSet (n : ℕ) (h : Polynomial K) : Finset (Polynomial K) := by
  classical
  exact (primeDivisors K h).filter (fun P => P.natDegree ∣ n)

def omittedMonics (n : ℕ) (h : Polynomial K) : Finset (Polynomial K) := by
  classical
  exact (monics K n).filter (fun f => ¬ IsCoprime f h)

def omittedNonzero (n : ℕ) (h : Polynomial K) : Finset (Polynomial K) := by
  classical
  exact (omittedMonics K n h).filter (fun f => vonMangoldt K f ≠ 0)

theorem omitted_weight_identity (n : ℕ) (h : Polynomial K)
    (hn : 0 < n) (hh : h ≠ 0) :
    (omittedMonics K n h).sum (vonMangoldt K) = missingWeight K n h := by
  classical
  have he : (omittedNonzero K n h).sum (vonMangoldt K) =
      (omittedMonics K n h).sum (vonMangoldt K) := by
    unfold omittedNonzero
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro f _
    by_cases hz : vonMangoldt K f = 0 <;> simp [hz]
  rw [← he]
  change _ = (omittedPrimeSet K n h).sum (fun P => (P.natDegree : ℝ))
  symm
  let encode : Polynomial K → Polynomial K := fun P => P^(n/P.natDegree)
  apply Finset.sum_bij (fun P _ => encode P)
  · intro P hP
    have hp := Finset.mem_filter.mp hP
    obtain ⟨hm,hi,hd⟩ := primeDivisor_properties K h P hp.1
    have hdpos := hi.natDegree_pos
    have hdiv := Nat.div_mul_cancel hp.2
    have hk : 0 < n/P.natDegree := by
      by_contra hzero
      rw [Nat.eq_zero_of_not_pos hzero,zero_mul] at hdiv
      omega
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_filter.mpr ⟨(mem_monics_iff K n _).mpr
      ⟨hm.pow _,by dsimp [encode]; rw [hm.natDegree_pow,hdiv]⟩,?_⟩,?_⟩
    · exact fun hc => ((coprime_prime_power_iff K P h hi _ hk).mp hc) hd
    · change vonMangoldt K (P^(n/P.natDegree)) ≠ 0
      rw [vonMangoldt_power K P hm hi _ hk]
      exact_mod_cast (Nat.ne_of_gt hdpos)
  · intro P hP R hR hEq
    have hp := primeDivisor_properties K h P (Finset.mem_filter.mp hP).1
    have hr := primeDivisor_properties K h R (Finset.mem_filter.mp hR).1
    have hpos (S : Polynomial K) (hS : S ∈ omittedPrimeSet K n h) : 0 < n/S.natDegree := by
      have ht := Nat.div_mul_cancel (Finset.mem_filter.mp hS).2
      by_cases hz : n/S.natDegree = 0
      · rw [hz,zero_mul] at ht
        omega
      · exact Nat.pos_of_ne_zero hz
    have hset : primeDivisors K (encode P) = primeDivisors K (encode R) := congrArg (primeDivisors K) hEq
    dsimp [encode] at hset
    rw [prime_power_support K P hp.1 hp.2.1 _ (hpos P hP),
      prime_power_support K R hr.1 hr.2.1 _ (hpos R hR)] at hset
    exact Finset.singleton_inj.mp hset
  · intro f hf
    have h0 := Finset.mem_filter.mp hf
    obtain ⟨P,hm,hi,e,he,hpe⟩ := vonMangoldt_nonzero_power K f h0.2
    have hfm := Finset.mem_filter.mp h0.1
    have hdeg := ((mem_monics_iff K n f).mp hfm.1).2
    rw [← hpe,hm.natDegree_pow] at hdeg
    have hdvd : P.natDegree ∣ n := ⟨e,hdeg.symm.trans (Nat.mul_comm e _)⟩
    have hp : P ∣ h := by
      by_cases hd : P ∣ h
      · exact hd
      · exfalso
        apply hfm.2
        rw [← hpe]
        exact (coprime_prime_power_iff K P h hi e he).mpr hd
    have hk : n/P.natDegree = e := by
      rw [← hdeg,Nat.mul_div_cancel _ hi.natDegree_pos]
    exact ⟨P,Finset.mem_filter.mpr ⟨(primeDivisor_mem_iff K P h hh hm hi).mpr hp,hdvd⟩,
      by dsimp [encode]; rw [hk,hpe]⟩
  · intro P hP
    have hp := primeDivisor_properties K h P (Finset.mem_filter.mp hP).1
    have ht := Nat.div_mul_cancel (Finset.mem_filter.mp hP).2
    have hk : 0 < n/P.natDegree := by
      by_cases hz : n/P.natDegree = 0
      · rw [hz,zero_mul] at ht
        omega
      · exact Nat.pos_of_ne_zero hz
    exact (vonMangoldt_power K P hp.1 hp.2.1 _ hk).symm

theorem omitted_weight_le_degree (n : ℕ) (h : Polynomial K)
    (hn : 0 < n) (hh : h ≠ 0) :
    (omittedMonics K n h).sum (vonMangoldt K) ≤ (h.natDegree : ℝ) := by
  rw [omitted_weight_identity K n h hn hh]
  exact (missingWeight_bounds K n h hh).2

/-- Coprimality depends only on the residue class. -/
theorem coprime_congr (f a g : Polynomial K) (h : g ∣ f-a) :
    IsCoprime f g ↔ IsCoprime a g := by
  obtain ⟨b,hb⟩ := h
  constructor
  · rintro ⟨x,y,he⟩
    refine ⟨x,x*b+y,?_⟩
    calc
      _ = x*f+y*g := by linear_combination -x*hb
      _ = 1 := he
  · rintro ⟨x,y,he⟩
    refine ⟨x,y-x*b,?_⟩
    calc
      _ = x*a+y*g := by linear_combination x*hb
      _ = 1 := he

theorem residue_remainder_mem (g f : Polynomial K) (hg : g.Monic) :
    f %ₘ g ∈ residues K g.natDegree := by
  apply (mem_residues_iff K _ _).mpr
  intro j hj
  apply Polynomial.coeff_eq_zero_of_degree_lt
  have hh := Polynomial.degree_modByMonic_lt f hg
  rw [Polynomial.degree_eq_natDegree hg.ne_zero] at hh
  exact lt_of_lt_of_le hh (by exact_mod_cast hj)

theorem remainder_congr (g f : Polynomial K) (hg : g.Monic) :
    g ∣ f - f %ₘ g := by
  refine ⟨f /ₘ g,?_⟩
  have h := Polynomial.modByMonic_add_div f hg
  linear_combination -h

theorem residue_remainder_unique (g f a : Polynomial K) (hg : g.Monic)
    (ha : a ∈ residues K g.natDegree) (hd : g ∣ f-a) :
    f %ₘ g = a := by
  have he := Polynomial.modByMonic_eq_of_dvd_sub hg hd
  rw [he]
  apply (Polynomial.modByMonic_eq_self_iff hg).mpr
  rw [Polynomial.degree_eq_natDegree hg.ne_zero]
  exact (Polynomial.degree_lt_iff_coeff_zero a g.natDegree).mpr ((mem_residues_iff K _ a).mp ha)

/-- Partition the progressions over actual unit residues. -/
theorem progression_mean_partition (n : ℕ) (g : Polynomial K) (hg : g.Monic) :
    (unitResidues K g).sum (progression K n g) =
      (coprimeMonics K n g).sum (vonMangoldt K) := by
  classical
  unfold progression
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  unfold coprimeMonics
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro f hf
  let a := f %ₘ g
  have ha : a ∈ residues K g.natDegree := residue_remainder_mem K g f hg
  have hd : g ∣ f-a := remainder_congr K g f hg
  have he := coprime_congr K f a g hd
  by_cases hc : IsCoprime f g
  · rw [if_pos hc]
    have hunit : a ∈ unitResidues K g := Finset.mem_filter.mpr ⟨ha,he.mp hc⟩
    rw [Finset.sum_eq_single a]
    · rw [if_pos hd]
    · intro b hb hne
      apply if_neg
      intro hdiv
      exact hne (residue_remainder_unique K g f b hg (Finset.mem_filter.mp hb).1 hdiv).symm
    · exact fun hnot => (hnot hunit).elim
  · rw [if_neg hc]
    apply Finset.sum_eq_zero
    intro b hb
    apply if_neg
    intro hdiv
    exact hc ((coprime_congr K f b g hdiv).mpr (Finset.mem_filter.mp hb).2)

/-- Discharge the arithmetic mean hypothesis used in Proposition 1. -/
theorem meanIdentityInput_proved : MeanIdentityInput K := by
  intro n g hg
  classical
  have hn : 0 < n := by
    have hm := hg.2.2.1
    have hcut := hg.2.2.2
    unfold cutoff at hcut
    omega
  rw [progression_mean_partition K n g hg.1]
  have hs := Finset.sum_filter_add_sum_filter_not (monics K n)
    (fun f => IsCoprime f g) (vonMangoldt K)
  change (coprimeMonics K n g).sum (vonMangoldt K) +
    (omittedMonics K n g).sum (vonMangoldt K) = _ at hs
  rw [omitted_weight_identity K n g hn hg.1.ne_zero,total_vonMangoldt K n hn] at hs
  linarith

#print axioms mobiusDegree_one
#print axioms mobiusDegree_large
#print axioms total_vonMangoldt
#print axioms coprime_prime_power_iff
#print axioms omitted_weight_identity
#print axioms omitted_weight_le_degree
#print axioms coprime_congr
#print axioms residue_remainder_mem
#print axioms remainder_congr
#print axioms residue_remainder_unique
#print axioms progression_mean_partition
#print axioms meanIdentityInput_proved

end
end TwinGoldFqt
