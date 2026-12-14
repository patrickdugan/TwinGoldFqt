import TwinGoldFqt.AveragedExceptions

/-! A uniform power saving after discarding small odd support and large
shared squarefree divisors. The remaining estimate is for the original
Möbius weight on the new derivative classes. -/
namespace TwinGoldFqt
noncomputable section
attribute [local instance] Classical.propDecidable
variable (K : Type*) [Field K] [Fintype K]

def splitLoss (p : ℕ) : ℝ := 1/(100000*(p : ℝ))

theorem split_numerics (p n d D : ℕ) (hp : 3 ≤ p) (hd : 200 ≤ d)
    (hn : n < 200*d) (hD : D = d-d/100) :
    let t := fiberDim p D
    let s := t/100
    1+s*p < D ∧ 2*splitLoss p*(n : ℝ) ≤ (s : ℝ)+1 ∧
    (D : ℝ)/2 + (n : ℝ)/4800 + 2*s + t ≤ (D : ℝ) - splitLoss p*n ∧
    splitLoss p*(n : ℝ) ≤ (↑(d/100 : ℕ) : ℝ) := by
  let t := fiberDim p D
  let s := t/100
  have hD0 : 0 < D := by omega
  obtain ⟨ht,_,hpt,ht'⟩ := fiberDim_bounds p D hp hD0
  have hnt : (n : ℝ) ≤ 203*D := by exact_mod_cast (show n ≤ 203*D by omega)
  have hs : (s : ℝ)*100 ≤ t := by exact_mod_cast (show s*100 ≤ t by omega)
  have hp' : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hsmall : splitLoss p ≤ 1/100000 := by
    unfold splitLoss
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hl := mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg (α := ℝ) n)
  refine ⟨?_,?_,?_,?_⟩
  · change 1+s*p < D
    by_cases h : t = 1
    · have hz : s=0 := by omega
      rw [hz,zero_mul]; omega
    have h₁ : p*(t-1)<D := (lt_fiberDim_iff p D (t-1) (by omega)).mp (by omega)
    have h₂ := Nat.mul_le_mul_left p (show s+1 ≤ t-1 by omega)
    rw [Nat.mul_add,mul_one,Nat.mul_comm p s] at h₂
    omega
  · have h₁ : (D : ℝ) ≤ (p : ℝ)*t := by exact_mod_cast hpt
    have h₂ : (t : ℝ) ≤ 100*((s : ℝ)+1) := by exact_mod_cast (show t ≤ 100*(s+1) by omega)
    change 2*splitLoss p*(n : ℝ) ≤ (s : ℝ)+1
    unfold splitLoss
    rw [show 2*(1/(100000*(p : ℝ)))*n = 2*n/(100000*(p : ℝ)) by ring]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [hnt,h₁,mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) p),
      Nat.cast_nonneg (α := ℝ) n]
  · change (D : ℝ)/2+n/4800+2*s+t ≤ (D : ℝ)-splitLoss p*n
    have : (198 : ℝ) ≤ D := by exact_mod_cast (show 198 ≤ D by omega)
    change (t : ℝ) ≤ _ at ht'
    linarith
  · have : (n : ℝ) ≤ 40000*(↑(d/100 : ℕ) : ℝ) := by
      exact_mod_cast (show n ≤ 40000*(d/100) by omega)
    linarith [Nat.cast_nonneg (α := ℝ) n]

omit [Fintype K] in
theorem split_cross_degree (Q B R T : Polynomial K) (n : ℕ)
    (hdeg : Q.natDegree + B.natDegree + 3*R.natDegree ≤ n)
    (ht : T.natDegree ≤ n) :
    (R^2*derivativeOffset K (Q*B*R) T).natDegree ≤ 2*n := by
  have h₁ := Polynomial.natDegree_mul_le (p := Q) (q := B)
  have h₂ := Polynomial.natDegree_mul_le (p := Q*B) (q := R)
  have h₃ := Polynomial.natDegree_derivative_le T
  have h₄ := Polynomial.natDegree_derivative_le (Q*B*R)
  have h₅ := Polynomial.natDegree_mul_le (p := Q*B*R) (q := T.derivative)
  have h₆ := Polynomial.natDegree_mul_le (p := (Q*B*R).derivative) (q := T)
  have h₇ := Polynomial.natDegree_sub_le (Q*B*R*T.derivative) ((Q*B*R).derivative*T)
  apply Polynomial.natDegree_mul_le.trans
  rw [Polynomial.natDegree_pow,derivativeOffset]
  omega

theorem overlap_saving (q L C e : ℝ) (D s : ℕ) (hq : 1 < q) (hC : 0 ≤ C)
    (hs : 2*e ≤ (s : ℝ)+1)
    (h : L*q^s ≤ C*qpow q e*q^D) :
    L ≤ C*q*qpow q ((D : ℝ)-e) := by
  have hq0 : 0 < q := by linarith
  apply (mul_le_mul_iff_left₀ (pow_pos hq0 s)).mp
  apply h.trans
  calc
    _ = C*qpow q (e+D) := by rw [qpow_add _ _ _ hq0,qpow_nat,mul_assoc]
    _ ≤ C*qpow q (1+((D : ℝ)-e)+s) :=
      mul_le_mul_of_nonneg_left (qpow_mono q hq.le (by linarith)) hC
    _ = _ := by
      rw [qpow_add _ _ _ hq0,qpow_add _ 1 _ hq0,qpow_nat]
      rw [show qpow q 1 = q from Real.rpow_one q]
      ring

def splitRegular (s : ℕ) (M N x y H r : Polynomial K) : Prop :=
  s < canonicalDegreeLabel K M H x r ∧ ¬ largeOverlap K s M N x y r

/-- Reassemble a weighted sum after the two exceptional sets are removed. -/
theorem regular_partition_bound (p D s : ℕ) [CharP K p] (hp : 3 ≤ p) (hd : 0 < D)
    (M N x y H : Polynomial K) (w : Polynomial K → ℝ) (hw : ∀ Y, |w Y| ≤ 1)
    (C e L J : ℝ) (hC : 0 ≤ C)
    (hl : (((monics K D).filter (fun Y => canonicalDegreeLabel K M H x Y.derivative ≤ s)).card : ℝ) ≤ L)
    (hj : (((monics K D).filter (fun Y => largeOverlap K s M N x y Y.derivative)).card : ℝ) ≤ J)
    (hgood : ∀ r ∈ derivativeValues K D, splitRegular K s M N x y H r →
      |(derivativeFiber K D r).sum w| ≤ C*qpow (fieldSize K) ((fiberDim p D : ℝ)-e)) :
    |(monics K D).sum w| ≤ C*qpow (fieldSize K) ((D : ℝ)-e)+ (L+J) := by
  classical
  let P := splitRegular K s M N x y H
  let S := monics K D
  let t := fiberDim p D
  have ht : t ≤ D := (fiberDim_bounds p D hp hd).2.1
  have hq := lt_trans zero_lt_one (fieldSize_gt_one K)
  rw [← Finset.sum_filter_add_sum_filter_not S (fun Y => P Y.derivative) w]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · rw [show S = monics K D from rfl,derivative_select_sum K D P w]
    refine (sum_bound_card _ _ _ (fun r hr => hgood r (Finset.mem_filter.mp hr).1
      (Finset.mem_filter.mp hr).2)).trans ?_
    have hcard : (((derivativeValues K D).filter P).card : ℝ) ≤ fieldSize K ^ (D-t) := by
      have h := Finset.card_le_card (Finset.filter_subset P (derivativeValues K D))
      rw [derivative_values_card K p D hp] at h
      unfold fieldSize t
      exact_mod_cast h
    apply (mul_le_mul_of_nonneg_right hcard (mul_nonneg hC (qpow_nonneg _ _ hq.le))).trans
    rw [show (D : ℝ)-e = (↑(D-t : ℕ) : ℝ)+((t : ℝ)-e) by rw [Nat.cast_sub ht]; ring,
      qpow_add _ _ _ hq,qpow_nat]
    unfold t
    exact le_of_eq (by ring)
  · let A := S.filter (fun Y => canonicalDegreeLabel K M H x Y.derivative ≤ s)
    let B := S.filter (fun Y => largeOverlap K s M N x y Y.derivative)
    have hu : S.filter (fun Y => ¬ P Y.derivative) ⊆ A ∪ B := by
      intro Y hY
      obtain ⟨hm,hn⟩ := Finset.mem_filter.mp hY
      by_cases h : canonicalDegreeLabel K M H x Y.derivative ≤ s
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm,h⟩)
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm,by
        by_contra h'
        exact hn ⟨lt_of_not_ge h,h'⟩⟩)
    apply (sum_bound_card _ _ 1 (fun _ _ => hw _)).trans
    rw [mul_one]
    exact le_trans (by exact_mod_cast (Finset.card_le_card hu).trans (Finset.card_union_le A B))
      (add_le_add hl hj)

#print axioms split_numerics
#print axioms split_cross_degree
#print axioms overlap_saving
#print axioms regular_partition_bound
end
end TwinGoldFqt
