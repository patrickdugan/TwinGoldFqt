import TwinGoldFqt.ExpansionProduct

/-! Pointwise Pellet identities for the two slopes after the common
auxiliary prime has been inserted. In the single branch the constant
remains the Möbius value of the original small divisor. -/
namespace TwinGoldFqt
noncomputable section
open Polynomial
open scoped Classical
variable (K : Type*) [Field K] [Fintype K]

theorem expansion_zero (n d t : ℕ) : PrimitiveExpansion K n d t 0 := by
  refine ⟨1,0,0,fun _ => 0,one_ne_zero,by simp,Nat.zero_le _,Nat.zero_le _,by simp,?_⟩
  exact fun i => Fin.elim0 i

theorem second_shift_product (p n l m : ℕ) [CharP K p] (hp : p.Prime) (ho : p ≠ 2)
    (B Q v W E : K[X]) (S : Finset K[X]) (hm : 0 < m)
    (hB : B.Monic ∨ (-B).Monic) (hc : IsCoprime B v)
    (he : E = if l ≤ n/2 then 1 else derivativeNumerator K B v W.derivative)
    (hz : E ≠ 0) (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    (hs : primeDivisors K E ⊆ S) :
    ∃ c : ℝ, |c| ≤ 1 ∧ ∀ Z : K[X], (W+Z^p).derivative = W.derivative →
      v+B*(W+Z^p) ∈ monics K m →
      longSecondWeight K n l Q (v+B*(W+Z^p)) =
        c * ∏ P ∈ S, (fiberShiftAt K P E B v W Z p hp : ℝ) := by
  classical
  by_cases hl : l ≤ n/2
  · rw [ite_eq_left hl] at he
    exact ⟨mobius K Q,mobius_abs_le_one K Q,fun Z _ _ => by
      simp [longSecondWeight,hl,he,fiberShiftAt_one]⟩
  rw [ite_eq_right hl] at he
  simp only [longSecondWeight,ite_eq_right hl]
  rcases hB with hB|hB
  · refine ⟨_,fiberFamilyScalar_abs K B v E m S,?_⟩
    intro Z hZ hf
    obtain ⟨h,hd⟩ := (mem_monics_iff K _ _).mp hf
    exact fiber_mobius_shifted_product K (pellet_norm_proved K) p hp ho B v W Z E m S
      hB hc h (hd.symm ▸ hm) hd ((numerator_eq_wronskian K B v _ _ hZ).symm.trans he.symm)
      hz hS hs
  · refine ⟨_,reflectedScalar_abs K (-B) v E m S,?_⟩
    intro Z hZ hf
    obtain ⟨h,hd⟩ := (mem_monics_iff K _ _).mp hf
    have hw := (numerator_eq_wronskian K B v _ _ hZ).symm.trans he.symm
    simpa only [neg_neg] using reflected_mobius_product K p hp ho (-B) v W Z E m S
      hB (goldbach_neg_coprime K _ _ hc) (by simpa only [neg_neg] using h)
      (by rw [neg_neg,hd]; exact hm) (by simpa only [neg_neg] using hd)
      (by simpa only [neg_neg] using hw) hz hS hs

theorem split_weight_expansion (p n j l d t m : ℕ) [CharP K p] (hp : p.Prime) (ho : p ≠ 2)
    (A B Q u v T W : K[X]) (hj : 0 < j) (hm : 0 < m)
    (hA : A.Monic) (hB : B.Monic ∨ (-B).Monic)
    (hc : IsCoprime A u) (hb : IsCoprime B v) (hT : T ≠ 0) (ha : IsCoprime A T)
    (ht : T.natDegree ≤ n) (hd : d ≤ n)
    (hdeg : A.natDegree+j+B.natDegree+m ≤ 2*n+2*(d/100))
    (hr : splitRegular K (t/100) A B u v (A*T) W.derivative)
    (hw : ∀ Z ∈ residues K t, (W+Z^p).derivative = W.derivative ∧
      u+A*(W+Z^p) ∈ monics K j ∧ v+B*(W+Z^p) ∈ monics K m) :
    PrimitiveExpansion K n d t (∑ Z ∈ residues K t,
      if IsCoprime (u+A*(W+Z^p)) T then
        mobius K (u+A*(W+Z^p))*longSecondWeight K n l Q (v+B*(W+Z^p)) else 0) := by
  classical
  let D := derivativeNumerator K A u W.derivative
  let E := if l ≤ n/2 then (1 : K[X]) else derivativeNumerator K B v W.derivative
  have hD : D ≠ 0 := by
    intro h
    have hh := hr.1
    change derivativeNumerator K A u W.derivative = 0 at h
    simp [canonicalDegreeLabel,h] at hh
  by_cases hE : E = 0
  · have hl : ¬ l ≤ n/2 := by intro h; simp [E,h] at hE
    rw [Finset.sum_eq_zero]
    · exact expansion_zero K n d t
    intro Z hZ
    obtain ⟨hz,_,hg⟩ := hw Z hZ
    have h := ((mem_monics_iff K _ _).mp hg).2
    have he : derivativeNumerator K B v W.derivative = 0 := by simpa [E,hl] using hE
    have hz' := zero_wronskian_mobius K (v+B*(W+Z^p)) B (by omega)
      (hb.add_mul_left_right _).symm ((numerator_eq_wronskian K B v _ _ hz).symm.trans he)
    simp [longSecondWeight,hl,hz']
  let S := primeDivisors K (D*E*T)
  have hS (P) (h : P ∈ S) : P.Monic ∧ Irreducible P :=
    ⟨(primeDivisor_properties K _ _ h).1,(primeDivisor_properties K _ _ h).2.1⟩
  have hsub (F : K[X]) (h : F ∣ D*E*T) : primeDivisors K F ⊆ S := by
    intro P hP
    obtain ⟨h₁,h₂,h₃⟩ := primeDivisor_properties K F P hP
    exact (primeDivisor_mem_iff K P _ (mul_ne_zero (mul_ne_zero hD hE) hT) h₁ h₂).mpr
      (dvd_trans h₃ h)
  obtain ⟨c,hc',hcZ⟩ := second_shift_product K p n l m hp ho B Q v W E S hm hB hb rfl hE hS
    (hsub E (dvd_mul_of_dvd_left (dvd_mul_left _ _) _))
  have hde : D.natDegree + E.natDegree ≤ 2*n+2*(d/100) := by
    obtain ⟨hz,hf,hg⟩ := hw 0 (by simp [mem_residues_iff])
    have h₁ := wronskian_degree K A (u+A*(W+0^p))
    have h₂ := wronskian_degree K B (v+B*(W+0^p))
    rw [← numerator_eq_wronskian K A u _ _ hz,((mem_monics_iff K _ _).mp hf).2] at h₁
    rw [← numerator_eq_wronskian K B v _ _ hz,((mem_monics_iff K _ _).mp hg).2] at h₂
    unfold D E
    split_ifs <;> (try rw [natDegree_one]) <;> omega
  have hF := natDegree_mul_le (p := D*E) (q := T)
  have hF' : (D*E*T).natDegree ≤ 4*n := by
    have := natDegree_mul_le (p := D) (q := E)
    omega
  let c₁ := fiberFamilyScalar K A u D j S
  have habs : |c₁*c| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (fiberFamilyScalar_abs K A u D j S)).trans hc'
  have hdiv : E ∣ derivativeNumerator K B v W.derivative := by unfold E; split_ifs <;> simp
  refine Eq.mpr (congrArg (PrimitiveExpansion K n d t) ?_)
    (regular_product_expansion K p n d t hp A B u v T W D E hA.ne_zero hE hT rfl hdiv hr
      hde hF' _ habs)
  apply Finset.sum_congr rfl
  intro Z hZ
  obtain ⟨hz,hf,hg⟩ := hw Z hZ
  obtain ⟨h₁,h₂⟩ := (mem_monics_iff K _ _).mp hf
  have hfirst := fiber_mobius_shifted_product K (pellet_norm_proved K) p hp ho A u W Z D j S
    hA hc h₁ (by omega) h₂ (numerator_eq_wronskian K A u _ _ hz).symm hD hS
    (hsub D (dvd_mul_of_dvd_left (dvd_mul_right _ _) _))
  have hgate := fiberGate_product K T (u+A*(W+Z^p)) hT S hS (hsub T (dvd_mul_left _ _))
  have he (P) (hP : P ∈ S) := fiberLocalAt_factor K P A B u v T W D E Z p hp (hS P hP) ha
  change _ = c₁*c * ∏ P ∈ S, fiberLocalAt K P A B u v T W D E Z p hp
  rw [Finset.prod_congr rfl he,Finset.prod_mul_distrib,Finset.prod_mul_distrib,
    ← hgate,hfirst,hcZ Z hz hg]
  unfold c₁
  split_ifs <;> ring

#print axioms expansion_zero
#print axioms second_shift_product
#print axioms split_weight_expansion
end
end TwinGoldFqt
