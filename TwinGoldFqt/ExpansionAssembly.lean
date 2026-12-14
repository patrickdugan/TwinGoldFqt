import TwinGoldFqt.ExpansionWeight

/-! Recover the expansion on the original eligible pairs, including
the reflected target of degree n. -/
namespace TwinGoldFqt
noncomputable section
open Polynomial
open scoped Classical
variable (K : Type*) [Field K] [Fintype K]

/-- Exact finite decomposition on every surviving signed class.
No estimate for a primitive sum is required in this input. -/
def SplitExpansionInput (p : ℕ) : Prop :=
  ∀ n j l, (j,l) ∈ longDegreeIndices n → ∀ T B Q, signedPair K n j l T B Q →
    let d := j-longSmallDegree n l
    let u := (longBasePoint K B Q T).1
    let v := (longBasePoint K B Q T).2
    200 ≤ d → ∀ R ∈ monics K (d/100), Irreducible R → IsCoprime R (Q*B*T) →
      ∀ a ∈ residues K R.natDegree, validClass K R Q B u v a →
      let D := d-R.natDegree
      let t := fiberDim p D
      ∀ Y ∈ monics K D,
        splitRegular K (t/100) (Q*R) (B*R) (u+Q*a) (v+B*a) (Q*R*T) Y.derivative →
        PrimitiveExpansion K n d t
          (∑ Z ∈ residues K t, longAffineWeight K n l T B Q (a+R*(Y+Z^p)))

theorem signed_monic_data (n j l : ℕ) (T B Q : K[X])
    (hjl : (j,l) ∈ longDegreeIndices n) (hs : signedPair K n j l T B Q)
    (u v : K[X]) (hu : u ∈ residues K Q.natDegree) (he : Q*v-B*u=T) :
    let k := longSmallDegree n l
    (B.Monic ∨ (-B).Monic) ∧ ∀ W ∈ monics K (j-k),
      u+Q*W ∈ monics K j ∧ v+B*W ∈ monics K (n-k) := by
  intro k
  obtain ⟨hj,hl⟩ := Finset.mem_product.mp hjl
  obtain ⟨hjr,hcut⟩ := Finset.mem_filter.mp hj
  have hjn : j ≤ n := by have := Finset.mem_range.mp hjr; omega
  have hln : l ≤ n := by have := Finset.mem_range.mp hl; omega
  have hkj := (long_case_degree n j _ hjn hcut (longSmallDegree_le n l hln)).1
  rcases hs with ⟨ht,hbq⟩|⟨_,⟨h,hh,rfl⟩,hbq⟩
  · obtain ⟨hb,hq⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hbq).1
    rw [((mem_monics_iff K _ Q).mp hq).2] at hu
    exact ⟨Or.inl ((mem_monics_iff K _ B).mp hb).1, fun W hW =>
      long_affine_degrees K n j k B Q T u v W hb hq hu hjn hkj ht.2 he hW⟩
  · obtain ⟨hb,hq⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hbq).1
    rw [((mem_monics_iff K _ Q).mp hq).2] at hu
    refine ⟨Or.inr ((mem_monics_iff K _ (-B)).mp hb).1,?_⟩
    intro W hW
    simpa only [neg_neg] using goldbach_affine_degrees K n j k (-B) Q h u v W hb hq hu hjn hkj
      hh (by simpa only [neg_neg] using he) hW

theorem split_expansion_proved (p : ℕ) [CharP K p] (hp : p.Prime) (ho : p ≠ 2) :
    SplitExpansionInput K p := by
  intro n j l hjl T B Q hs d u v hd R hR hi hcop a ha hv D t Y hY hr
  have h2 := odd_field_two_ne_zero K p (by have := hp.two_le; omega)
  obtain ⟨_,hq,_,hT,ht,hbq,hbt,hqt,hdeg⟩ := signed_pair_data K n j l T B Q h2 hjl hs
  obtain ⟨hu,he⟩ := longBasePoint_spec K B Q T hq hbq
  obtain ⟨hb,hw⟩ := signed_monic_data K n j l T B Q hjl hs u v hu he
  obtain ⟨hR',hρ⟩ := (mem_monics_iff K _ _).mp hR
  obtain ⟨h₁,h₂⟩ := split_coprime K R Q B u v T a hi hqt hbt he hv
  have hB : (B*R).Monic ∨ (-(B*R)).Monic := by
    rcases hb with hb|hb
    · exact Or.inl (hb.mul hR')
    · exact Or.inr (by simpa only [neg_mul] using hb.mul hR')
  have hjn : j ≤ n := by
    have := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp hjl).1).1
    omega
  let k := longSmallDegree n l
  change 200 ≤ j-k at hd
  change Q.natDegree+B.natDegree+(j-k) ≤ n at hdeg
  have hsum : (Q*R).natDegree+j+(B*R).natDegree+(n-k) ≤ 2*n+2*(d/100) := by
    have := natDegree_mul_le (p := Q) (q := R)
    have := natDegree_mul_le (p := B) (q := R)
    omega
  have he₁ (X : K[X]) : u+Q*(a+R*X) = u+Q*a+Q*R*X := by ring
  have he₂ (X : K[X]) : v+B*(a+R*X) = v+B*a+B*R*X := by ring
  change PrimitiveExpansion K n d t (∑ Z ∈ residues K t,
    if IsCoprime (u+Q*(a+R*(Y+Z^p))) T then
      mobius K (u+Q*(a+R*(Y+Z^p)))*longSecondWeight K n l Q (v+B*(a+R*(Y+Z^p))) else 0)
  simp_rw [he₁,he₂]
  apply split_weight_expansion K p n j l d t (n-k) hp ho (Q*R) (B*R) Q _ _ T Y
    (by omega) (by omega) (hq.mul hR') hB h₁.symm h₂.symm hT
    (hqt.mul_left (hcop.of_isCoprime_of_dvd_right (dvd_mul_left _ _))) ht (by unfold d; omega)
    hsum hr
  intro Z hZ
  obtain ⟨hm,hder⟩ := derivative_fiber_power_point K p D hp Y Z hY hZ
  have hlt : R.natDegree < d := by change 200 ≤ d at hd; omega
  have h₃ := long_affine_monic K d R.natDegree R a (Y+Z^p)
    ((mem_monics_iff K _ _).mpr ⟨hR',rfl⟩) ha hlt hm
  exact ⟨hder,by simpa only [he₁,he₂] using hw _ h₃⟩

#print axioms signed_monic_data
#print axioms split_expansion_proved
end
end TwinGoldFqt
