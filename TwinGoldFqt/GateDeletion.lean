import TwinGoldFqt.CharacterComparison

/-! Exact deletion of forbidden residue classes in the restricted and
complete averages. No geometric comparison is used for the deleted class. -/
namespace TwinGoldFqt
noncomputable section
attribute [local instance] Classical.propDecidable

theorem tail_nonnegative (M t : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ binomialTail M t x := by
  unfold binomialTail
  exact Finset.sum_nonneg fun i _ => by positivity

theorem tail_pascal (M t : ℕ) (x : ℝ) :
    binomialTail (M+1) t x = binomialTail M t x + x * binomialTail M (t-1) x := by
  let w := fun (m s i : ℕ) => if s-1 ≤ i then (m.choose i : ℝ)*x^i else 0
  have he (m s : ℕ) : binomialTail m s x = ∑ i ∈ Finset.range (m+1), w m s i := by
    rw [binomialTail,Finset.sum_filter]
  have h0 : w (M+1) t 0 = w M t 0 := by simp [w]
  have hs (i : ℕ) : w (M+1) t (i+1) = w M t (i+1) + x * w M (t-1) i := by
    have hh : t-1-1 ≤ i ↔ t-1 ≤ i+1 := by omega
    simp only [w,hh,Nat.choose_succ_succ',Nat.cast_add,pow_succ]
    split_ifs <;> ring
  have hz : w M t (M+1) = 0 := by simp [w]
  have hpad : (∑ i ∈ Finset.range (M+1), w M t i) =
      ∑ i ∈ Finset.range (M+1+1), w M t i := by rw [Finset.sum_range_succ _ (M+1),hz,add_zero]
  rw [he,he,he,hpad,Finset.sum_range_succ' _ (M+1),Finset.sum_range_succ' (w M t) (M+1)]
  simp_rw [h0,hs,Finset.sum_add_distrib,← Finset.mul_sum]
  ring

theorem tail_mono_budget (M N t : ℕ) (x : ℝ) (hx : 0 ≤ x) (h : M ≤ N) :
    binomialTail M t x ≤ binomialTail N t x := by
  induction N, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    rw [tail_pascal]
    exact ih.trans (le_add_of_nonneg_right (mul_nonneg hx (tail_nonnegative _ _ _ hx)))

theorem tail_at_zero (M : ℕ) (x : ℝ) (hx : 0 ≤ x) : 1 ≤ binomialTail M 0 x := by
  have h := tail_mono_budget 0 M 0 x hx (Nat.zero_le _)
  simpa [binomialTail] using h

/-- Keep the terms selecting none or all of e conjugate labels. -/
theorem tail_block (M e t : ℕ) (x : ℝ) (hx : 0 ≤ x) (he : 0 < e) :
    binomialTail M t x + x^e * binomialTail M (t-e) x ≤ binomialTail (M+e) t x := by
  induction e, he using Nat.le_induction generalizing t with
  | base => rw [pow_one,tail_pascal]
  | succ e he ih =>
    have h := (le_add_of_nonneg_left (tail_nonnegative M (t-1) x hx)).trans (ih (t-1))
    rw [← Nat.add_assoc,tail_pascal,pow_succ',mul_assoc,show t-(e+1) = t-1-e by omega]
    exact add_le_add (tail_mono_budget M _ _ _ hx (by omega)) (mul_le_mul_of_nonneg_left h hx)

variable (K : Type*) [Field K] [Fintype K]

def lowMean (t : ℕ) (F : Polynomial K → ℝ) : ℝ :=
  (∑ z ∈ residues K t, F z) / fieldSize K ^ t

theorem lowMean_abs (t : ℕ) (F : Polynomial K → ℝ) (h : ∀ z, |F z| ≤ 1) :
    |lowMean K t F| ≤ 1 := by
  have hq : 0 < fieldSize K := lt_trans zero_lt_one (fieldSize_gt_one K)
  rw [lowMean,abs_div,abs_of_pos (pow_pos hq _)]
  apply (div_le_iff₀ (pow_pos hq _)).mpr
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _z ∈ residues K t, (1 : ℝ) := Finset.sum_le_sum fun z _ => h z
    _ = _ := by simp [residues_card,fieldSize]

theorem residue_degree_iff (t : ℕ) (z : Polynomial K) :
    z ∈ residues K t ↔ z.degree < (t : WithBot ℕ) :=
  (mem_residues_iff K t z).trans (Polynomial.degree_lt_iff_coeff_zero z t).symm

theorem residue_inclusion (s t : ℕ) (z : Polynomial K) (h : s ≤ t) (hz : z ∈ residues K s) :
    z ∈ residues K t :=
  (mem_residues_iff K t z).mpr fun i hi => (mem_residues_iff K s z).mp hz i (h.trans hi)

theorem residue_mul_iff (P z : Polynomial K) (hm : P.Monic) (s : ℕ) :
    P*z ∈ residues K (P.natDegree+s) ↔ z ∈ residues K s := by
  by_cases hz : z = 0
  · simp [hz,residue_degree_iff]
  rw [residue_degree_iff,residue_degree_iff,Polynomial.degree_eq_natDegree (mul_ne_zero hm.ne_zero hz),
    Polynomial.degree_eq_natDegree hz,Polynomial.natDegree_mul hm.ne_zero hz]
  exact_mod_cast (Nat.add_lt_add_iff_left P.natDegree :
    P.natDegree + z.natDegree < P.natDegree + s ↔ z.natDegree < s)

/-- Conditional expectation on one residue class. This includes s = 0. -/
theorem slice_mean (P a : Polynomial K) (hm : P.Monic) (ha : a ∈ residues K P.natDegree)
    (s : ℕ) (F : Polynomial K → ℝ) :
    lowMean K (P.natDegree+s) (fun z => if P ∣ z-a then F z else 0) =
      (1 / fieldSize K)^P.natDegree * lowMean K s (fun y => F (a+P*y)) := by
  classical
  have ha' := residue_inclusion K _ (P.natDegree+s) a (by omega) ha
  have he : (∑ y ∈ residues K s, F (a+P*y)) =
      ∑ z ∈ (residues K (P.natDegree+s)).filter (fun z => P ∣ z-a), F z := by
    apply Finset.sum_bij (fun y _ => a+P*y)
    · intro y hy
      exact Finset.mem_filter.mpr ⟨residues_add K _ _ _ ha'
        ((residue_mul_iff K P y hm s).mpr hy),by simp⟩
    · intro y _ z _ h
      exact mul_left_cancel₀ hm.ne_zero (add_left_cancel h)
    · intro z hz
      obtain ⟨hz, y,hy⟩ := Finset.mem_filter.mp hz
      have h := residues_sub K _ _ _ hz ha'
      rw [hy] at h
      exact ⟨y,(residue_mul_iff K P y hm s).mp h,by rw [← hy]; ring⟩
    · intros; rfl
  unfold lowMean
  rw [← Finset.sum_filter,← he,pow_add,div_pow,one_pow]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem slice_small (P a : Polynomial K) (hm : P.Monic) (t : ℕ) (ht : t ≤ P.natDegree)
    (F : Polynomial K → ℝ) (hF : ∀ z, |F z| ≤ 1) :
    |lowMean K t (fun z => if P ∣ z-a then F z else 0)| ≤ (1 / fieldSize K)^t := by
  classical
  let S := (residues K t).filter (fun z => P ∣ z-a)
  have hs : S.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro z hz y hy
    have hu (w : Polynomial K) (hw : w ∈ S) : a %ₘ P = w := by
      obtain ⟨hw,hd⟩ := Finset.mem_filter.mp hw
      apply residue_remainder_unique K P a w hm (residue_inclusion K _ _ _ ht hw)
      simpa only [neg_sub] using dvd_neg.mpr hd
    exact (hu z hz).symm.trans (hu y hy)
  have hq : 0 < fieldSize K := lt_trans zero_lt_one (fieldSize_gt_one K)
  rw [lowMean,← Finset.sum_filter,abs_div,abs_of_pos (pow_pos hq _),div_pow,one_pow]
  apply div_le_div_of_nonneg_right _ (pow_pos hq _).le
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _z ∈ S, (1 : ℝ) := Finset.sum_le_sum fun z _ => hF z
    _ = (S.card : ℝ) := by simp
    _ ≤ 1 := by exact_mod_cast hs


/-- Uniformity under affine substitutions is needed because the restriction
to a removed residue class replaces Z by a + P Y. The second mean can be
taken over any sufficiently long residue box. -/
def AffineComparison (M : ℕ) (F : Polynomial K → ℝ) : Prop :=
  (∀ z, |F z| ≤ 1) ∧
  ∀ A B : Polynomial K, ∀ t b : ℕ, 0 < t → M ≤ b →
    |lowMean K t (fun z => F (A+B*z)) - lowMean K b (fun z => F (A+B*z))| ≤
      2 * binomialTail M t (1/Real.sqrt (fieldSize K))

theorem affine_comparison_mono (M N : ℕ) (F : Polynomial K → ℝ) (h : M ≤ N)
    (H : AffineComparison K M F) : AffineComparison K N F := by
  refine ⟨H.1,?_⟩
  intro A B t b ht hb
  exact (H.2 A B t b ht (h.trans hb)).trans
    (mul_le_mul_of_nonneg_left (tail_mono_budget M N t _ (by positivity) h) (by norm_num))

theorem affine_comparison_one : AffineComparison K 0 (fun _ => 1) := by
  have hq : 0 < fieldSize K := lt_trans zero_lt_one (fieldSize_gt_one K)
  have he (t : ℕ) : lowMean K t (fun _ => 1) = 1 := by
    have hz := (pow_pos hq t).ne'
    simp only [lowMean,Finset.sum_const,nsmul_eq_mul,mul_one,residues_card,Nat.cast_pow]
    exact div_self hz
  refine ⟨by simp,?_⟩
  intro A B t b ht hb
  rw [he,he,sub_self,abs_zero]
  exact mul_nonneg (by norm_num) (tail_nonnegative _ _ _ (by positivity))

theorem affine_slice_difference (M : ℕ) (F : Polynomial K → ℝ) (H : AffineComparison K M F)
    (A B P a : Polynomial K) (hm : P.Monic) (ha : a ∈ residues K P.natDegree)
    (t b : ℕ) (hb : M+P.natDegree ≤ b) :
    let G := fun z => if P ∣ z-a then F (A+B*z) else 0
    |lowMean K t G - lowMean K b G| ≤
      2 * ((1/Real.sqrt (fieldSize K))^(min t P.natDegree) *
        binomialTail M (t-P.natDegree) (1/Real.sqrt (fieldSize K))) := by
  classical
  let q := fieldSize K
  let x := 1 / Real.sqrt q
  have hq : 1 < q := fieldSize_gt_one K
  have hq0 : 0 < q := by linarith
  have hx : 0 ≤ x := by unfold x; positivity
  have hratio : 1 / q ≤ x := by
    apply one_div_le_one_div_of_le (Real.sqrt_pos.mpr hq0)
    nlinarith [Real.sq_sqrt hq0.le]
  let R := fun z => F (A+B*z)
  let G := fun z => if P ∣ z-a then R z else 0
  let S := fun y => F ((A+B*a)+(B*P)*y)
  have hs (n : ℕ) (hn : P.natDegree ≤ n) :
      lowMean K n G = (1 / q)^P.natDegree * lowMean K (n-P.natDegree) S := by
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hn
    have he : (fun y => R (a+P*y)) = S := by
      funext y
      dsimp [R,S]
      congr 1
      ring
    rw [Nat.add_sub_cancel_left]
    exact (slice_mean K P a hm ha s R).trans (by rw [he])
  change |lowMean K t G - lowMean K b G| ≤
    2 * (x^(min t P.natDegree) * binomialTail M (t-P.natDegree) x)
  rw [hs b (by omega)]
  rcases le_or_gt t P.natDegree with ht|ht
  · have hsmall := slice_small K P a hm t ht R (fun z => H.1 _)
    have hlarge : |(1 / q)^P.natDegree * lowMean K (b-P.natDegree) S| ≤ x^t := by
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (1 / q)^P.natDegree)]
      apply (mul_le_of_le_one_right (by positivity) (lowMean_abs K _ S (fun z => H.1 _))).trans
      exact (pow_le_pow_of_le_one (by positivity : 0 ≤ 1 / q)
        (by rw [div_le_iff₀ hq0]; linarith) ht).trans (pow_le_pow_left₀ (by positivity) hratio _)
    rw [min_eq_left ht,Nat.sub_eq_zero_of_le ht]
    have hst := hsmall.trans (pow_le_pow_left₀ (by positivity : 0 ≤ 1 / q) hratio t)
    have hu := le_mul_of_one_le_right (pow_nonneg hx t) (tail_at_zero M x hx)
    apply (abs_sub _ _).trans
    linarith only [hst,hlarge,hu]
  · rw [hs t ht.le,← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (1 / q)^P.natDegree),
      min_eq_right ht.le]
    have hu : |lowMean K (t-P.natDegree) S - lowMean K (b-P.natDegree) S| ≤
        2 * binomialTail M (t-P.natDegree) x :=
      H.2 (A+B*a) (B*P) _ _ (by omega) (by omega)
    apply (mul_le_mul (pow_le_pow_left₀ (by positivity) hratio _) hu (abs_nonneg _) (pow_nonneg hx _)).trans
    exact le_of_eq (by ring)

theorem affine_delete_class (M : ℕ) (F : Polynomial K → ℝ) (H : AffineComparison K M F)
    (A B P a : Polynomial K) (hm : P.Monic) (hp : 0 < P.natDegree)
    (ha : a ∈ residues K P.natDegree) (t b : ℕ) (ht : 0 < t) (hb : M+P.natDegree ≤ b) :
    let G := fun z => if P ∣ z-a then 0 else F (A+B*z)
    |lowMean K t G - lowMean K b G| ≤
      2 * binomialTail (M+P.natDegree) t (1/Real.sqrt (fieldSize K)) := by
  classical
  let x := 1/Real.sqrt (fieldSize K)
  have hx : 0 ≤ x := by unfold x; positivity
  let R := fun z => F (A+B*z)
  let S := fun z => if P ∣ z-a then R z else 0
  let G := fun z => if P ∣ z-a then 0 else R z
  have he (n : ℕ) : lowMean K n G = lowMean K n R - lowMean K n S := by
    unfold lowMean
    rw [← sub_div,← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro z _
    dsimp [G,S]
    split_ifs <;> simp
  have hsum := tail_block M (min t P.natDegree) t x hx (by omega)
  rw [show t-min t P.natDegree = t-P.natDegree by omega] at hsum
  have hbound := hsum.trans (tail_mono_budget _ (M+P.natDegree) t x hx (by omega))
  change |lowMean K t G - lowMean K b G| ≤ 2 * binomialTail (M+P.natDegree) t x
  rw [he,he,sub_sub_sub_comm]
  apply (abs_sub _ _).trans
  exact (add_le_add (H.2 A B t b ht (by omega))
    (affine_slice_difference K M F H A B P a hm ha t b hb)).trans (by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left hbound (by norm_num))

/-- A forbidden residue costs its degree even when the affine multiplier
vanishes at that prime. In the latter case the gate is constant. -/
theorem affine_delete (M : ℕ) (F : Polynomial K → ℝ) (H : AffineComparison K M F)
    (P : Polynomial K) (hm : P.Monic) (hi : Irreducible P) (c : AdjoinRoot P) :
    AffineComparison K (M+P.natDegree) (fun z => if AdjoinRoot.mk P z = c then 0 else F z) := by
  classical
  letI : Fact (Irreducible P) := ⟨hi⟩
  let L := AdjoinRoot.mk P
  refine ⟨fun z => ?_,?_⟩
  · split_ifs
    · simp
    · exact H.1 z
  intro A B t b ht hb
  by_cases hz : L B = 0
  · by_cases hc : L A = c
    · simp only [map_add,map_mul,show AdjoinRoot.mk P B = 0 from hz,zero_mul,add_zero,
        show AdjoinRoot.mk P A = c from hc,if_true,lowMean,Finset.sum_const_zero,zero_div,sub_self,abs_zero]
      exact mul_nonneg (by norm_num) (tail_nonnegative _ _ _ (by positivity))
    · simp only [map_add,map_mul,show AdjoinRoot.mk P B = 0 from hz,zero_mul,add_zero,
        if_neg (show AdjoinRoot.mk P A ≠ c from hc)]
      exact (affine_comparison_mono K M (M+P.natDegree) F (by omega) H).2 A B t b ht hb
  obtain ⟨f,hf⟩ := AdjoinRoot.mk_surjective ((c-L A)/L B)
  let a := f %ₘ P
  have he : L a = (c-L A)/L B :=
    (AdjoinRoot.mk_eq_mk.mpr (remainder_congr K P f hm)).symm.trans hf
  have hiff (z : Polynomial K) : AdjoinRoot.mk P (A+B*z) = c ↔ P ∣ z-a := by
    change L (A+B*z) = c ↔ P ∣ z-a
    rw [← AdjoinRoot.mk_eq_mk]
    change L (A+B*z) = c ↔ L z = L a
    rw [map_add,map_mul,he,eq_div_iff hz]
    constructor <;> intro h <;> linear_combination h
  simp_rw [hiff]
  exact affine_delete_class K M F H A B P a hm hi.natDegree_pos
    (residue_remainder_mem K P f hm) t b ht hb

#print axioms tail_nonnegative
#print axioms tail_pascal
#print axioms tail_mono_budget
#print axioms tail_at_zero
#print axioms tail_block
#print axioms lowMean_abs
#print axioms residue_degree_iff
#print axioms residue_inclusion
#print axioms residue_mul_iff
#print axioms slice_mean
#print axioms slice_small
#print axioms affine_comparison_mono
#print axioms affine_comparison_one
#print axioms affine_slice_difference
#print axioms affine_delete_class
#print axioms affine_delete
end
end TwinGoldFqt
