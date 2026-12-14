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
end
end TwinGoldFqt
