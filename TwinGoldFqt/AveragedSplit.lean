import TwinGoldFqt.OddSupport

/-! Fresh primes, change of variables and exceptional classes for the
averaged variant of the long sums. The multiplier B can have either sign. -/
namespace TwinGoldFqt
noncomputable section
attribute [local instance] Classical.propDecidable
variable (K : Type*) [Field K] [Fintype K]

/-- An elementary estimate with slack at the manuscript threshold. -/
theorem fresh_prime_slack (q r : ℕ) (hq : 4096^2 ≤ q) (hr : 2 ≤ r) :
    (80000*r + (r+1)^2*q^(r/2))*r < q^r := by
  have hq1 : 1 ≤ q := by omega
  have hpow : 1 ≤ q^(r/2) := Nat.one_le_pow _ _ hq1
  have h8 : r^3 ≤ 8^(r-1) := by
    have h2 : r ≤ 2^(r-1) := by
      have := Nat.lt_two_pow_self (n := r-1)
      omega
    calc
      _ ≤ (2^(r-1))^3 := Nat.pow_le_pow_left h2 _
      _ = _ := by rw [← pow_mul,Nat.mul_comm, pow_mul]; norm_num
  have hbig : 80004*8^(r-1) < q^(r-r/2) := by
    have hh : 80004 < 512^2 := by norm_num
    calc
      _ < 512^2*8^(r-1) := Nat.mul_lt_mul_of_pos_right hh (by positivity)
      _ ≤ 512^r*8^r := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hr)
        (Nat.pow_le_pow_right (by decide) (by omega))
      _ = 4096^r := by rw [← mul_pow]; norm_num
      _ ≤ (4096^2)^(r-r/2) := by
        rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ _ := Nat.pow_le_pow_left hq _
  calc
    _ ≤ (80000*r^2*q^(r/2) + (2*r)^2*q^(r/2))*r := by
      have hrr : r ≤ r^2 := by nlinarith
      apply Nat.mul_le_mul_right
      exact Nat.add_le_add ((Nat.mul_le_mul_left 80000 hrr).trans
        (Nat.le_mul_of_pos_right _ hpow)) (Nat.mul_le_mul_right _
          (Nat.pow_le_pow_left (by omega) _))
    _ = (80004*r^3)*q^(r/2) := by ring
    _ < q^(r-r/2)*q^(r/2) := Nat.mul_lt_mul_of_pos_right
      (lt_of_le_of_lt (Nat.mul_le_mul_left _ h8) hbig) hpow
    _ = _ := by rw [← pow_add,Nat.sub_add_cancel (by omega)]

/-- Avoid all prime factors of G with one prime of exactly the desired
degree. A mere upper bound on the degree would not bound the bad classes. -/
theorem fresh_prime_exact (G : Polynomial K) (hg : G ≠ 0) (r : ℕ)
    (hq : 4096^2 ≤ Fintype.card K) (hr : 2 ≤ r) (hdeg : G.natDegree ≤ 80000*r) :
    ∃ R ∈ monics K r, Irreducible R ∧ IsCoprime R G := by
  classical
  by_contra h
  let S := (monics K r).filter (fun f => vonMangoldt K f ≠ 0)
  have hsub : S ⊆ primeDivisors K G ∪ possibleProperPowers K r := by
    intro f hf
    obtain ⟨hm,hw⟩ := Finset.mem_filter.mp hf
    by_cases hi : Irreducible f
    · have hd : f ∣ G := by
        by_contra hd
        exact h ⟨f,hm,hi,(hi.coprime_iff_not_dvd.mpr hd)⟩
      exact Finset.mem_union_left _ ((primeDivisor_mem_iff K f G hg
        ((mem_monics_iff K r f).mp hm).1 hi).mpr hd)
    exact Finset.mem_union_right _ (nonprime_nonzero_weight_is_proper K r f hm hi hw)
  have hcard : (primeDivisors K G).card ≤ G.natDegree := by
    calc
      _ = ∑ _P ∈ primeDivisors K G, 1 := by simp
      _ ≤ ∑ P ∈ primeDivisors K G, P.natDegree := Finset.sum_le_sum fun P hp =>
        (primeDivisor_properties K G P hp).2.1.natDegree_pos
      _ ≤ _ := distinct_divisor_degree_bound K _ G hg (primeDivisor_properties K G)
  have hb := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (hcard.trans hdeg) (possibleProperPowers_card K r)))
  have hs : S.card*r < Fintype.card K ^ r :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ hb) (fresh_prime_slack _ _ hq hr)
  have he : fieldSize K ^ r ≤ (S.card : ℝ)*r := by
    rw [← total_vonMangoldt K r (by omega)]
    calc
      _ = S.sum (vonMangoldt K) := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro f hf h
        by_contra hn
        exact h (Finset.mem_filter.mpr ⟨hf,hn⟩)
      _ ≤ ∑ _f ∈ S, (r : ℝ) := by
        apply Finset.sum_le_sum
        intro f hf
        have hh := (mem_monics_iff K r f).mp (Finset.mem_filter.mp hf).1
        simpa only [hh.2] using vonMangoldt_le_degree K f hh.1.ne_zero
      _ = _ := by simp
  unfold fieldSize at he
  exact hs.not_ge (by exact_mod_cast he)

theorem monic_residue_split (d : ℕ) (R : Polynomial K) (hm : R.Monic)
    (hd : R.natDegree < d) (w : Polynomial K → ℝ) :
    (monics K d).sum w = ∑ a ∈ residues K R.natDegree,
      ∑ Y ∈ monics K (d-R.natDegree), w (a+R*Y) := by
  classical
  have hR := (mem_monics_iff K R.natDegree R).mpr ⟨hm,rfl⟩
  symm
  rw [← Finset.sum_product']
  apply Finset.sum_bij (fun z _ => z.1+R*z.2)
  · intro z hz
    obtain ⟨ha,hy⟩ := Finset.mem_product.mp hz
    exact long_affine_monic K d _ R z.1 z.2 hR ha hd hy
  · rintro ⟨a,Y⟩ ha ⟨b,Z⟩ hb he
    change a+R*Y = b+R*Z at he
    have heq : a=b := by
      have hdvd : R ∣ a-b := ⟨Z-Y,by linear_combination he⟩
      exact (residue_remainder_unique K R a a hm (Finset.mem_product.mp ha).1
        (by simp)).symm.trans (residue_remainder_unique K R a b hm
          (Finset.mem_product.mp hb).1 hdvd)
    subst b
    exact Prod.ext rfl (mul_left_cancel₀ hm.ne_zero (add_left_cancel he))
  · intro W hw
    have ha := residue_remainder_mem K R W hm
    have he := (Polynomial.modByMonic_add_div W R).symm
    exact ⟨(W %ₘ R,W /ₘ R),Finset.mem_product.mpr
      ⟨ha,long_affine_monic_inverse K d _ _ _ _ W hR ha hd hw he⟩,he.symm⟩
  · intros; rfl

theorem one_bad_class (R Q u : Polynomial K) (hm : R.Monic) (hc : IsCoprime R Q) :
    ((residues K R.natDegree).filter (fun a => R ∣ u+Q*a)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  obtain ⟨ha,ha'⟩ := Finset.mem_filter.mp ha
  obtain ⟨hb,hb'⟩ := Finset.mem_filter.mp hb
  have h := dvd_sub ha' hb'
  rw [add_sub_add_left_eq_sub,← mul_sub] at h
  exact (residue_remainder_unique K R a a hm ha (by simp)).symm.trans
    (residue_remainder_unique K R a b hm hb (hc.dvd_of_dvd_mul_left h))

def validClass (R Q B u v a : Polynomial K) : Prop :=
  (¬ R ∣ u+Q*a) ∧ (¬ R ∣ v+B*a)

theorem two_bad_classes (R Q B u v : Polynomial K) (hm : R.Monic)
    (hc : IsCoprime R Q) (hb : IsCoprime R B) :
    ((residues K R.natDegree).filter (fun a => ¬ validClass K R Q B u v a)).card ≤ 2 := by
  let s := residues K R.natDegree
  have h : s.filter (fun a => ¬ validClass K R Q B u v a) ⊆
      s.filter (fun a => R ∣ u+Q*a) ∪ s.filter (fun a => R ∣ v+B*a) := by
    intro a ha
    obtain ⟨ha,hn⟩ := Finset.mem_filter.mp ha
    by_cases hq : R ∣ u+Q*a
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha,hq⟩)
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha,by
      by_contra h
      exact hn ⟨hq,h⟩⟩)
  exact (Finset.card_le_card h).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (one_bad_class K R Q u hm hc) (one_bad_class K R B v hm hb)))

theorem split_coprime (R Q B u v T a : Polynomial K) (hi : Irreducible R)
    (hc : IsCoprime Q T) (hb : IsCoprime B T) (he : Q*v-B*u=T)
    (ha : validClass K R Q B u v a) :
    IsCoprime (u+Q*a) (Q*R) ∧ IsCoprime (v+B*a) (B*R) := by
  obtain ⟨h₁,h₂⟩ := affine_coprime_coefficients K B Q T u v a hb hc he
  exact ⟨h₁.mul_right (hi.coprime_iff_not_dvd.mpr ha.1).symm,
    h₂.mul_right (hi.coprime_iff_not_dvd.mpr ha.2).symm⟩

theorem sum_bound_card {ι : Type*} (s : Finset ι) (w : ι → ℝ) (C : ℝ)
    (hw : ∀ i ∈ s, |w i| ≤ C) : |s.sum w| ≤ s.card*C := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  exact (Finset.sum_le_sum hw).trans (by simp)

theorem split_estimate (R Q B u v : Polynomial K) (d : ℕ) (hm : R.Monic)
    (hc : IsCoprime R Q) (hb : IsCoprime R B) (hd : R.natDegree < d)
    (w : Polynomial K → ℝ) (hw : ∀ z, |w z| ≤ 1)
    (C : ℝ) (hC : 0 ≤ C)
    (H : ∀ a ∈ residues K R.natDegree, validClass K R Q B u v a →
      |∑ Y ∈ monics K (d-R.natDegree), w (a+R*Y)| ≤ C) :
    |(monics K d).sum w| ≤ fieldSize K ^ R.natDegree*C + 2*fieldSize K ^ (d-R.natDegree) := by
  let s := residues K R.natDegree
  let g := validClass K R Q B u v
  let F := fun a => ∑ Y ∈ monics K (d-R.natDegree), w (a+R*Y)
  rw [monic_residue_split K d R hm hd w,← Finset.sum_filter_add_sum_filter_not s g F]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · refine (sum_bound_card _ _ C ?_).trans ?_
    · intro a ha
      exact H a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2
    apply mul_le_mul_of_nonneg_right _ hC
    have h := Finset.card_le_card (Finset.filter_subset g s)
    unfold s at h
    rw [residues_card] at h
    unfold fieldSize
    exact_mod_cast h
  · have hq := (fieldSize_gt_one K).le
    refine (sum_bound_card _ _ (fieldSize K ^ (d-R.natDegree)) ?_).trans ?_
    · intro a _
      simpa only [monics_card,Nat.cast_pow,fieldSize,mul_one] using
        sum_bound_card (monics K (d-R.natDegree)) (fun Y => w (a+R*Y)) 1 (fun _ _ => hw _)
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg (zero_le_one.trans hq) _)
    exact_mod_cast two_bad_classes K R Q B u v hm hc hb

#print axioms fresh_prime_slack
#print axioms fresh_prime_exact
#print axioms monic_residue_split
#print axioms one_bad_class
#print axioms two_bad_classes
#print axioms split_coprime
#print axioms sum_bound_card
#print axioms split_estimate
end
end TwinGoldFqt
