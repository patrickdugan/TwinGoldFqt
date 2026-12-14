import TwinGoldFqt.AveragedBound

/-! Apply the numerical estimates to the new classes, uniformly in the
target. The degree of the reflected target can be exactly n. -/
namespace TwinGoldFqt
noncomputable section
attribute [local instance] Classical.propDecidable
variable (K : Type*) [Field K] [Fintype K]

def FactorControl (p : ℕ) (A : ℝ) : Prop :=
  ∀ (n : ℕ) (E : Polynomial K), E ≠ 0 → E.natDegree ≤ 2*n →
    (2 : ℝ)^(primeDivisors K E).card ≤ A*qpow (fieldSize K) (splitLoss p*n)

def GoodSplitBound (p n d : ℕ) (Q B T u v R a : Polynomial K)
    (w : Polynomial K → ℝ) (C c : ℝ) : Prop :=
  let D := d-R.natDegree
  let t := fiberDim p D
  ∀ r ∈ derivativeValues K D,
    splitRegular K (t/100) (Q*R) (B*R) (u+Q*a) (v+B*a) (Q*R*T) r →
    |∑ Y ∈ derivativeFiber K D r, w (a+R*Y)| ≤ C*qpow (fieldSize K) ((t : ℝ)-c*n)

theorem class_bound (p n d : ℕ) [CharP K p] (hp : p.Prime) (hp3 : 3 ≤ p)
    (hd : 200 ≤ d) (hn : n < 200*d) (hq : 2 ≤ fieldSize K)
    (Q B T u v R a : Polynomial K) (hQ : Q.Monic) (hT : T ≠ 0)
    (ht : T.natDegree ≤ n) (hu : u ∈ residues K Q.natDegree) (he : Q*v-B*u=T)
    (hdeg : Q.natDegree+B.natDegree+3*R.natDegree ≤ n)
    (hR : R.Monic) (hi : Irreducible R) (hc : IsCoprime R (Q*B*T))
    (hr : R.natDegree = d/100) (ha : a ∈ residues K R.natDegree)
    (A L C c : ℝ) (hA : 0 ≤ A) (hL : 0 ≤ L) (hC : 0 ≤ C) (hl : c ≤ splitLoss p)
    (hbin : BinControl K A) (hfac : FactorControl K p L)
    (w : Polynomial K → ℝ) (hw : ∀ W, |w W| ≤ 1)
    (H : GoodSplitBound K p n d Q B T u v R a w C c) :
    |∑ Y ∈ monics K (d-R.natDegree), w (a+R*Y)| ≤
      (C+(A+L*fieldSize K))*qpow (fieldSize K) ((↑(d-R.natDegree : ℕ) : ℝ)-c*n) := by
  let D := d-R.natDegree
  let t := fiberDim p D
  let s := t/100
  let E := R^2 * derivativeOffset K (Q*B*R) T
  let e := splitLoss p*(n : ℝ)
  let b := qpow (fieldSize K) ((D : ℝ)-c*n)
  have hq0 : 0 < fieldSize K := by linarith
  have hm : e ≥ c*n := mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _)
  obtain ⟨hprobe,hs,htiny,_⟩ := split_numerics p n d D hp3 hd hn (by unfold D; omega)
  have hE : E ≠ 0 := auxiliary_cross_ne_zero K Q B T R hi hc
  have hsmall : (((monics K D).filter (fun Y =>
      canonicalDegreeLabel K (Q*R) (Q*R*T) (u+Q*a) Y.derivative ≤ s)).card : ℝ) ≤ A*b := by
    have hx : (u+Q*a).natDegree ≤ (Q*R).natDegree := by
      apply (Polynomial.natDegree_add_le _ _).trans
      rw [hQ.natDegree_mul hR]
      have := residue_natDegree_le K _ _ hu
      have := residue_natDegree_le K _ _ ha
      have hmul := Polynomial.natDegree_mul_le (p := Q) (q := a)
      omega
    have h₁ : (Q*R).natDegree ≤ n := by rw [hQ.natDegree_mul hR]; omega
    have h₂ : (Q*R*T).natDegree ≤ 2*n := Polynomial.natDegree_mul_le.trans (by omega)
    apply (small_label_count K p n D s hp.pos hq _ _ _ (hQ.mul hR)
      (mul_ne_zero (hQ.mul hR).ne_zero hT) (by omega) h₂ hx A hA hbin).trans
    apply mul_le_mul_of_nonneg_left _ hA
    exact qpow_mono _ (by linarith) (htiny.trans (sub_le_sub_left hm _))
  have hover : (((monics K D).filter (fun Y => largeOverlap K s (Q*R) (B*R)
      (u+Q*a) (v+B*a) Y.derivative)).card : ℝ) ≤ L*fieldSize K*b := by
    have hu' := overlap_union K p D s hp hprobe Q B u v R a hi (by rwa [he])
    dsimp only at hu'
    rw [he] at hu'
    have hfac' := hfac n E hE (split_cross_degree K Q B R T n hdeg ht)
    apply le_trans (overlap_saving (fieldSize K) _ L e D s (fieldSize_gt_one K) hL (by unfold e; rw [← mul_assoc]; exact hs) ?_)
    · exact mul_le_mul_of_nonneg_left (qpow_mono _ (by linarith) (sub_le_sub_left hm _))
        (mul_nonneg hL hq0.le)
    apply le_trans _ (mul_le_mul_of_nonneg_right hfac' (pow_nonneg hq0.le D))
    unfold fieldSize E
    exact_mod_cast hu'
  have h := regular_partition_bound K p D s hp3 (by unfold D; omega)
    (Q*R) (B*R) (u+Q*a) (v+B*a) (Q*R*T) (fun Y => w (a+R*Y)) (fun _ => hw _)
    C (c*n) _ _ hC hsmall hover H
  exact h.trans (le_of_eq (by unfold b D; ring))

theorem split_power (q c : ℝ) (d r n : ℕ) (hq : 0 < q) (hr : r ≤ d) :
    q^r * qpow q ((↑(d-r : ℕ) : ℝ)-c*n) = qpow q ((d : ℝ)-c*n) := by
  rw [← qpow_nat,← qpow_add _ _ _ hq,Nat.cast_sub hr]
  congr 1
  ring

/-- The degree cut d ≥ 200 is local to the construction. Below it,
n < 40000 and the trivial bound has a uniform constant. -/
theorem averaged_pair_bound (p n d : ℕ) [CharP K p] (hp : p.Prime) (hp3 : 3 ≤ p)
    (hn : n < 200*d) (hq : 4096^2 ≤ Fintype.card K)
    (Q B T u v : Polynomial K) (hQ : Q.Monic) (hB : B ≠ 0) (hT : T ≠ 0)
    (ht : T.natDegree ≤ n) (hu : u ∈ residues K Q.natDegree) (he : Q*v-B*u=T)
    (hdeg : Q.natDegree+B.natDegree+d ≤ n)
    (A L C c : ℝ) (hA : 0 ≤ A) (hL : 0 ≤ L) (hC : 0 ≤ C) (hl : c ≤ splitLoss p)
    (hbin : BinControl K A) (hfac : FactorControl K p L)
    (w : Polynomial K → ℝ) (hw : ∀ W, |w W| ≤ 1)
    (H : 200 ≤ d → ∀ R ∈ monics K (d/100), Irreducible R → IsCoprime R (Q*B*T) →
      ∀ a ∈ residues K R.natDegree, validClass K R Q B u v a →
      GoodSplitBound K p n d Q B T u v R a w C c) :
    |(monics K d).sum w| ≤
      (C+(A+L*fieldSize K)+(2+fieldSize K))*qpow (fieldSize K) ((d : ℝ)-c*n) := by
  have hq' : 2 ≤ fieldSize K := by
    unfold fieldSize
    exact_mod_cast (show 2 ≤ Fintype.card K by omega)
  have hq0 : 0 < fieldSize K := by linarith
  have hpos := qpow_nonneg (fieldSize K) ((d : ℝ)-c*n) hq0.le
  by_cases hd : 200 ≤ d
  · have h₁ := Polynomial.natDegree_mul_le (p := Q) (q := B)
    have h₂ := Polynomial.natDegree_mul_le (p := Q*B) (q := T)
    obtain ⟨R,hR,hi,hc⟩ := fresh_prime_exact K (Q*B*T)
      (mul_ne_zero (mul_ne_zero hQ.ne_zero hB) hT) (d/100) hq (by omega) (by omega)
    obtain ⟨hm,hr⟩ := (mem_monics_iff K _ R).mp hR
    have hr' : R.natDegree < d := by omega
    let U := C+(A+L*fieldSize K)
    have hU : 0 ≤ U := by unfold U; positivity
    apply (split_estimate K R Q B u v d hm hc.of_mul_right_left.of_mul_right_left
      hc.of_mul_right_left.of_mul_right_right hr' w hw
      (U*qpow (fieldSize K) ((↑(d-R.natDegree : ℕ) : ℝ)-c*n))
      (mul_nonneg hU (qpow_nonneg _ _ hq0.le)) (fun a ha hv =>
        class_bound K p n d hp hp3 hd hn hq' Q B T u v R a hQ hT ht hu he
          (by omega) hm hi hc hr ha A L C c hA hL hC hl hbin hfac w hw (H hd R hR hi hc a ha hv))).trans
    rw [mul_left_comm _ U,split_power _ _ _ _ _ hq0 hr'.le,add_mul _ (2+fieldSize K)]
    apply add_le_add le_rfl
    refine (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0:ℝ) ≤ 2)).trans
      (mul_le_mul_of_nonneg_right (by linarith) hpos)
    rw [← qpow_nat, Nat.cast_sub hr'.le]
    apply qpow_mono _ (by linarith)
    have hnum := (split_numerics p n d (d-d/100) hp3 hd hn rfl).2.2.2
    rw [hr]
    exact sub_le_sub_left ((mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _)).trans hnum) _
  · have h1 : c ≤ 1/100000 := hl.trans
      (one_div_le_one_div_of_le (by norm_num) (by
        have : (3 : ℝ) ≤ p := by exact_mod_cast hp3
        linarith))
    have hsmall : c*(n : ℝ) ≤ 1 := by
      have hn' : (n : ℝ) < 40000 := by exact_mod_cast (show n < 40000 by omega)
      linarith [mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) n)]
    apply (sum_bound_card _ _ 1 (fun _ _ => hw _)).trans
    rw [monics_card,Nat.cast_pow,mul_one]
    change fieldSize K ^ d ≤ _
    calc
      _ = qpow (fieldSize K) (d : ℝ) := (qpow_nat _ _).symm
      _ ≤ qpow (fieldSize K) (1+((d : ℝ)-c*n)) := qpow_mono _ (by linarith) (by linarith)
      _ ≤ _ := by
        rw [qpow_add _ _ _ hq0,show qpow (fieldSize K) 1 = fieldSize K from Real.rpow_one _]
        exact mul_le_mul_of_nonneg_right (by nlinarith) hpos

#print axioms class_bound
#print axioms split_power
#print axioms averaged_pair_bound
end
end TwinGoldFqt
