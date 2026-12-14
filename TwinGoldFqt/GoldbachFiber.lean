import TwinGoldFqt.GoldbachLong
import TwinGoldFqt.FiberSpecialization

/-! Reflection in the second family. We retain the monic coefficient B for
Pellet and use -B in the CRT model. Thus the second numerator in the CRT
model is minus the monic Wronskian in the upper branch. -/
namespace TwinGoldFqt
noncomputable section
attribute [local instance] Classical.propDecidable
open Polynomial UniqueFactorizationMonoid
variable (K : Type*) [Field K] [Fintype K]

theorem goldbach_affine_degrees (n j k : ℕ) (B Q h u v W : Polynomial K)
    (hB : B ∈ monics K (n-j)) (hQ : Q ∈ monics K k)
    (hu : u ∈ residues K k) (hj : j ≤ n) (hkj : k < j)
    (hh : h ∈ residues K n) (h0 : Q*v-(-B)*u=goldbachTarget K n h)
    (hW : W ∈ monics K (j-k)) :
    u+Q*W ∈ monics K j ∧ v+(-B)*W ∈ monics K (n-k) := by
  have hC := long_affine_monic K j k Q u W hQ hu hkj hW
  have hN := monic_mul_mem K (n-j) j B (u+Q*W) hB hC
  rw [Nat.sub_add_cancel hj] at hN
  have hNm := goldbach_partner_monic K n h _ hh hN
  have he : goldbachTarget K n h-B*(u+Q*W)=Q*(v+(-B)*W) := by linear_combination -h0
  obtain ⟨hm,hd⟩ := (mem_monics_iff K k Q).mp hQ
  have hZ := monic_factor_mem K n _ Q _ hNm hm he
  rw [hd] at hZ
  exact ⟨hC,hZ⟩

theorem goldbach_weight_reflection (n l : ℕ) (h B Q : Polynomial K) :
    goldbachAffineWeight K n l h B Q =
      longAffineWeight K n l (goldbachTarget K n h) (-B) Q := by
  funext W
  simp only [goldbachAffineWeight,longAffineWeight,neg_mul,sub_eq_add_neg]

/-- Collect the hypotheses used by the two Wronskians, including the full target gates. -/
theorem goldbach_fiber_data (n j l : ℕ) (h B Q W : Polynomial K)
    (hh : h ∈ residues K n) (hjl : (j,l) ∈ longDegreeIndices n)
    (hbq : (B,Q) ∈ longEligiblePairs K n j (longSmallDegree n l) (goldbachTarget K n h))
    (hW : W ∈ monics K (j-longSmallDegree n l)) :
    let T := goldbachTarget K n h
    let u := (longBasePoint K (-B) Q T).1
    let v := (longBasePoint K (-B) Q T).2
    let k := longSmallDegree n l
    k < j ∧ j ≤ n ∧ Q.Monic ∧ B.Monic ∧ IsCoprime Q T ∧ IsCoprime Q u ∧ IsCoprime B v ∧
    (u+Q*W) ∈ monics K j ∧ (v+(-B)*W) ∈ monics K (n-k) ∧
    IsCoprime (u+Q*W) Q ∧ IsCoprime (v+(-B)*W) (-B) := by
  let T := goldbachTarget K n h
  let k := longSmallDegree n l
  obtain ⟨hj,hl⟩ := Finset.mem_product.mp hjl
  obtain ⟨hjr,hcut⟩ := Finset.mem_filter.mp hj
  have hjn : j ≤ n := by have := Finset.mem_range.mp hjr; omega
  have hln : l ≤ n := by have := Finset.mem_range.mp hl; omega
  have hkj := (long_case_degree n j k hjn hcut (longSmallDegree_le n l hln)).1
  obtain ⟨hm,hB,hQ,hBQ⟩ := Finset.mem_filter.mp hbq
  obtain ⟨hBm,hQm⟩ := Finset.mem_product.mp hm
  obtain ⟨hq,hd⟩ := (mem_monics_iff K k Q).mp hQm
  have hb := longBasePoint_spec K (-B) Q T hq (goldbach_neg_coprime K B Q hBQ)
  rw [hd] at hb
  have hc := affine_coprime_coefficients K (-B) Q T _ _ 0
    (goldbach_neg_coprime K B T hB) hQ hb.2
  have hw := affine_coprime_coefficients K (-B) Q T _ _ W
    (goldbach_neg_coprime K B T hB) hQ hb.2
  have hg := goldbach_affine_degrees K n j k B Q h _ _ W hBm hQm hb.1 hjn hkj hh hb.2 hW
  refine ⟨hkj,hjn,hq,((mem_monics_iff K _ B).mp hBm).1,hQ,?_,?_,hg.1,hg.2,hw⟩
  · simpa using hc.1.symm
  · simpa using goldbach_neg_coprime K (-B) _ hc.2.symm

theorem goldbach_zero_weight (n j l : ℕ) (h B Q W r : Polynomial K)
    (hh : h ∈ residues K n) (hjl : (j,l) ∈ longDegreeIndices n)
    (hbq : (B,Q) ∈ longEligiblePairs K n j (longSmallDegree n l) (goldbachTarget K n h))
    (hW : W ∈ monics K (j-longSmallDegree n l)) (hr : W.derivative=r)
    (hz : longD1 K (goldbachTarget K n h) (-B) Q r = 0 ∨
      longD2 K n l (goldbachTarget K n h) (-B) Q r = 0) :
    goldbachAffineWeight K n l h B Q W = 0 := by
  let T := goldbachTarget K n h
  let u := (longBasePoint K (-B) Q T).1
  let v := (longBasePoint K (-B) Q T).2
  obtain ⟨hkj,hjn,_,_,_,_,_,hf,hg,hc,hz'⟩ := goldbach_fiber_data K n j l h B Q W hh hjl hbq hW
  have hd := ((mem_monics_iff K j (u+Q*W)).mp hf).2
  have he := ((mem_monics_iff K (n-longSmallDegree n l) (v+(-B)*W)).mp hg).2
  rw [goldbach_weight_reflection]
  change (if IsCoprime (u+Q*W) T then mobius K (u+Q*W) *
    longSecondWeight K n l Q (v+(-B)*W) else 0) = 0
  rcases hz with hz | hz
  · have hD : Q*(u+Q*W).derivative-Q.derivative*(u+Q*W)=0 := by
      rw [← numerator_eq_wronskian K Q u W r hr]
      exact hz
    simp [zero_wronskian_mobius K (u+Q*W) Q (by omega) hc hD]
  · by_cases hl : l ≤ n/2
    · simp [longD2,hl] at hz
    · have hD : (-B)*(v+(-B)*W).derivative-(-B).derivative*(v+(-B)*W)=0 := by
        rw [← numerator_eq_wronskian K (-B) v W r hr]
        simpa only [longD2,if_neg hl] using hz
      have hmu := zero_wronskian_mobius K (v+(-B)*W) (-B) (by omega) hz' hD
      simp only [longSecondWeight,if_neg hl,hmu,mul_zero,ite_self]

theorem goldbach_numerator_degree_sum (n j l : ℕ) (h B Q r : Polynomial K)
    (hh : h ∈ residues K n) (hjl : (j,l) ∈ longDegreeIndices n)
    (hbq : (B,Q) ∈ longEligiblePairs K n j (longSmallDegree n l) (goldbachTarget K n h))
    (hr : r ∈ derivativeValues K (j-longSmallDegree n l)) :
    (longD1 K (goldbachTarget K n h) (-B) Q r).natDegree +
    (longD2 K n l (goldbachTarget K n h) (-B) Q r).natDegree ≤ 2*n := by
  let k := longSmallDegree n l
  let T := goldbachTarget K n h
  let u := (longBasePoint K (-B) Q T).1
  let v := (longBasePoint K (-B) Q T).2
  obtain ⟨W,hW,hWr⟩ := long_derivative_witness K (j-k) r hr
  obtain ⟨hkj,hjn,_,_,_,_,_,hf,hg,_⟩ := goldbach_fiber_data K n j l h B Q W hh hjl hbq hW
  obtain ⟨hb,hq⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hbq).1
  have hd := ((mem_monics_iff K j (u+Q*W)).mp hf).2
  have he := ((mem_monics_iff K (n-k) (v+(-B)*W)).mp hg).2
  have h₁ := wronskian_degree K Q (u+Q*W)
  have h₂ := wronskian_degree K (-B) (v+(-B)*W)
  rw [← numerator_eq_wronskian K Q u W r hWr,hd,((mem_monics_iff K k Q).mp hq).2] at h₁
  rw [← numerator_eq_wronskian K (-B) v W r hWr,he,natDegree_neg,
    ((mem_monics_iff K (n-j) B).mp hb).2] at h₂
  change (derivativeNumerator K Q u r).natDegree +
    (if l ≤ n/2 then (1 : Polynomial K) else derivativeNumerator K (-B) v r).natDegree ≤ _
  split_ifs
  · rw [natDegree_one]
    omega
  · omega

theorem goldbach_conductor_le (n j l : ℕ) (h B Q r : Polynomial K)
    (hh : h ∈ residues K n) (h2 : (2 : K) ≠ 0) (hjl : (j,l) ∈ longDegreeIndices n)
    (hbq : (B,Q) ∈ longEligiblePairs K n j (longSmallDegree n l) (goldbachTarget K n h))
    (hr : r ∈ derivativeValues K (j-longSmallDegree n l)) :
    longPunctureCount K n l (goldbachTarget K n h) (-B) Q r ≤ 3*n := by
  let T := goldbachTarget K n h
  obtain ⟨ht,hd⟩ := goldbach_target_properties K n h hh h2
  have hsum := goldbach_numerator_degree_sum K n j l h B Q r hh hjl hbq hr
  unfold longPunctureCount
  split_ifs with hz
  · omega
  · push_neg at hz
    have hS := longPrimeSet_good K n l T (-B) Q r
    apply le_trans (puncture_degree_budget K _ _ T hz.1 hz.2 ht _ _ (fun P hP =>
      familyPunctureBudget_le K Q (-B) T _ _ P hz.1 hz.2 (hS P hP).1 (hS P hP).2))
    dsimp only [T]
    omega

theorem reflectedLabel_degree (n j l : ℕ) (h B Q r : Polynomial K)
    (hjl : (j,l) ∈ longDegreeIndices n)
    (hbq : (B,Q) ∈ longEligiblePairs K n j (longSmallDegree n l) h)
    (hr : r ∈ derivativeValues K (j-longSmallDegree n l)) :
    longLabel K h (-B) Q r ≤ 2*n := by
  classical
  let k := longSmallDegree n l
  have hjl' := Finset.mem_product.mp hjl
  have hj := Finset.mem_filter.mp hjl'.1
  have hjn : j ≤ n := by have := Finset.mem_range.mp hj.1; omega
  have hln : l ≤ n := by have := Finset.mem_range.mp hjl'.2; omega
  have hk := longSmallDegree_le n l hln
  have hkj := (long_case_degree n j k hjn hj.2 hk).1
  have hb := Finset.mem_filter.mp hbq
  have hm := Finset.mem_product.mp hb.1
  obtain ⟨hQ,hQd⟩ := (mem_monics_iff K k Q).mp hm.2
  have hbase := longBasePoint_spec K (-B) Q h hQ (goldbach_neg_coprime K B Q hb.2.2.2)
  have hu := residue_natDegree_le K Q.natDegree _ hbase.1
  have hlabel := canonicalDegreeLabel_le K (j-k) Q (Q*h) (longBasePoint K (-B) Q h).1 r hu hr
  change longLabel K h (-B) Q r ≤ _
  change canonicalDegreeLabel K Q (Q*h) (longBasePoint K (-B) Q h).1 r ≤ _
  rw [hQd] at hlabel
  omega

theorem reflectedLabel_uniform (hq : 2 ≤ fieldSize K) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (n : ℕ) (h : Polynomial K), h ≠ 0 ∧ h.natDegree ≤ n →
      ∀ j l, (j,l) ∈ longDegreeIndices n →
      ∀ B Q, (B,Q) ∈ longEligiblePairs K n j (longSmallDegree n l) h →
      ∀ nu : ℕ, (((derivativeValues K (j-longSmallDegree n l)).filter
        (fun r => longLabel K h (-B) Q r = nu)).card : ℝ) ≤
        A*qpow (fieldSize K) (((j-longSmallDegree n l : ℕ) : ℝ)/2+
          (n : ℝ)/4800+(nu : ℝ)) := by
  obtain ⟨A,hA,hbins⟩ := canonicalDegreeLabel_uniform K (1/4800) (by norm_num) hq
  refine ⟨A,hA,?_⟩
  intro n h hh j l hjl B Q hbq nu
  let k := longSmallDegree n l
  have hjl' := Finset.mem_product.mp hjl
  have hln : l ≤ n := by have := Finset.mem_range.mp hjl'.2; omega
  have hk := longSmallDegree_le n l hln
  have hb := Finset.mem_filter.mp hbq
  have hm := Finset.mem_product.mp hb.1
  obtain ⟨hQ,hQd⟩ := (mem_monics_iff K k Q).mp hm.2
  have hbase := longBasePoint_spec K (-B) Q h hQ (goldbach_neg_coprime K B Q hb.2.2.2)
  have hu := residue_natDegree_le K Q.natDegree _ hbase.1
  have hdegQ : Q.natDegree ≤ 2*n := by omega
  have hdegH : (Q*h).natDegree ≤ 2*n := by
    have h := Polynomial.natDegree_mul_le (p := Q) (q := h)
    have hh' := hh.2
    omega
  have hcount := hbins n (j-k) nu Q (Q*h) (longBasePoint K (-B) Q h).1 hQ
    (mul_ne_zero hQ.ne_zero hh.1) hdegQ hdegH hu
  simpa only [k,longLabel,show (1/4800 : ℝ)*(n : ℝ)=(n : ℝ)/4800 by ring] using! hcount

theorem reflectedCompleteProduct_bound (p n j l : ℕ) [CharP K p]
    (hp : p.Prime) (hodd : p ≠ 2) (h B Q r : Polynomial K)
    (hh : h ≠ 0)
    (hbq : (B,Q) ∈ longEligiblePairs K n j (longSmallDegree n l) h)
    (hz : longD1 K h (-B) Q r ≠ 0) :
    |actualCompleteProduct K p n j l hp h (-B) Q r| ≤
      qpow (fieldSize K) (-(longLabel K h (-B) Q r : ℝ)) := by
  classical
  have hb := Finset.mem_filter.mp hbq
  have hm := Finset.mem_product.mp hb.1
  have hQ := ((mem_monics_iff K _ Q).mp hm.2).1
  have hbase := longBasePoint_spec K (-B) Q h hQ (goldbach_neg_coprime K B Q hb.2.2.2)
  have hsub : ordinaryFactors K (Q*h) (longD1 K h (-B) Q r) ⊆ longPrimeSet K n l h (-B) Q r := by
    intro P hP
    have h₁ := Finset.mem_filter.mp hP
    have h₂ := Finset.mem_filter.mp h₁.1
    have h₃ : P ∈ primeDivisors K (longD1 K h (-B) Q r) := by
      rw [← factorSupport_eq_primeDivisors K _ hz]
      exact h₂.1
    unfold longPrimeSet
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl h₃)))
  unfold actualCompleteProduct
  have hprod := completeMean_product K Q (-B) (longBasePoint K (-B) Q h).1
    (longBasePoint K (-B) Q h).2 h (longRepresentative K (j-longSmallDegree n l) r)
    (longD1 K h (-B) Q r) (longD2 K n l h (-B) Q r) p hp hodd hbase.2 hQ.ne_zero hh
    (fieldSize_gt_one K).le (longPrimeSet K n l h (-B) Q r) hsub
  have hlabel : longLabel K h (-B) Q r = (canonicalPart K (Q*h) (longD1 K h (-B) Q r)).natDegree := by
    unfold longLabel canonicalDegreeLabel
    change (if longD1 K h (-B) Q r = 0 then 0 else _) = _
    rw [if_neg hz]
    rfl
  rw [hlabel]
  exact hprod

theorem reflected_multiplicity (D P : Polynomial K) :
    factorMultiplicity K (-D) P = factorMultiplicity K D P := by
  classical
  have ha : Associated (-D) D := ⟨-1, by simp⟩
  unfold factorMultiplicity
  rw [ha.normalizedFactors_eq]

section Character
variable [DecidableEq K]
local instance reflectedFintype (P : Polynomial K) [Fact P.Monic] :
    Fintype (AdjoinRoot P) := quotientFintype K P Fact.out
local instance reflectedDecEq (P : Polynomial K) :
    DecidableEq (AdjoinRoot P) := Classical.decEq _

def reflectionSign (P D B : Polynomial K) : ℤ := by
  classical
  exact if h : P.Monic ∧ Irreducible P then
    letI : Fact P.Monic := ⟨h.1⟩
    letI : Fact (Irreducible P) := ⟨h.2⟩
    quadraticChar (AdjoinRoot P) (-1) ^ localExponent K D (-B) P
  else 1

theorem reflectionSign_abs (P D B : Polynomial K) : |reflectionSign K P D B| ≤ 1 := by
  classical
  unfold reflectionSign
  split_ifs with h
  · letI : Fact P.Monic := ⟨h.1⟩
    letI : Fact (Irreducible P) := ⟨h.2⟩
    rw [abs_pow]
    simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _)
      (quadratic_abs_le_one (AdjoinRoot P) (-1)) (localExponent K D (-B) P)
  · norm_num

theorem reflected_shift (P D B v W Z : Polynomial K) (p : ℕ) [CharP K p]
    (hp : p.Prime) (hodd : p ≠ 2) (hP : P.Monic ∧ Irreducible P) :
    fiberShiftAt K P (-D) B v (-W) (-Z) p hp =
      reflectionSign K P D B * fiberShiftAt K P D (-B) v W Z p hp := by
  classical
  letI : Fact P.Monic := ⟨hP.1⟩
  letI : Fact (Irreducible P) := ⟨hP.2⟩
  letI : Fact p.Prime := ⟨hp⟩
  have hchar := residue_ringChar K P p hp
  letI : CharP (AdjoinRoot P) p := hchar ▸ (ringChar.charP (AdjoinRoot P))
  have hexp : localExponent K (-D) B P = localExponent K D (-B) P := by
    simp only [localExponent,dvd_neg,reflected_multiplicity]
  have harg : AdjoinRoot.mk P (-Z) - residueShiftRoot K P B v (-W) p hp =
      (-1) * (AdjoinRoot.mk P Z - residueShiftRoot K P (-B) v W p hp) := by
    apply (frobeniusEquiv (AdjoinRoot P) p).injective
    change (_ : AdjoinRoot P)^p = (_ : AdjoinRoot P)^p
    rw [neg_one_mul,(hp.odd_of_ne_two hodd).neg_pow,residueShiftRoot_power K P B v (-W) p hp,
      residueShiftRoot_power K P (-B) v W p hp,map_neg,map_neg,map_neg,
      (hp.odd_of_ne_two hodd).neg_pow,div_neg_eq_neg_div]
    ring
  unfold fiberShiftAt reflectionSign
  rw [dif_pos hP,dif_pos hP,dif_pos hP,harg,hexp,map_mul,mul_pow]

def reflectedScalar (B v D : Polynomial K) (m : ℕ) (S : Finset (Polynomial K)) : ℝ :=
  fiberFamilyScalar K B v (-D) m S * ∏ P ∈ S, (reflectionSign K P D B : ℝ)

theorem reflectedScalar_abs (B v D : Polynomial K) (m : ℕ) (S : Finset (Polynomial K)) :
    |reflectedScalar K B v D m S| ≤ 1 := by
  unfold reflectedScalar
  rw [abs_mul]
  apply mul_le_one₀ (fiberFamilyScalar_abs K B v (-D) m S) (abs_nonneg _)
  rw [Finset.abs_prod]
  apply Finset.prod_le_one₀ (fun _ _ => abs_nonneg _)
  intro P _
  exact_mod_cast reflectionSign_abs K P D B

theorem reflected_mobius_product (p : ℕ) [CharP K p] (hp : p.Prime) (hodd : p ≠ 2)
    (B v W Z D : Polynomial K) (m : ℕ) (S : Finset (Polynomial K))
    (hB : B.Monic) (hc : IsCoprime B v)
    (hf : (v+(-B)*(W+Z^p)).Monic) (hn : 0 < (v+(-B)*(W+Z^p)).natDegree)
    (hd : (v+(-B)*(W+Z^p)).natDegree=m)
    (hD : (-B)*(v+(-B)*(W+Z^p)).derivative-(-B).derivative*(v+(-B)*(W+Z^p))=D)
    (hz : D ≠ 0) (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    (hs : primeDivisors K D ⊆ S) :
    mobius K (v+(-B)*(W+Z^p)) =
      reflectedScalar K B v D m S * ∏ P ∈ S, (fiberShiftAt K P D (-B) v W Z p hp : ℝ) := by
  classical
  have he : v+B*(-W+(-Z)^p) = v+(-B)*(W+Z^p) := by
    rw [(hp.odd_of_ne_two hodd).neg_pow]
    ring
  have hs' : primeDivisors K (-D) ⊆ S := by
    intro P hP
    obtain ⟨hm,hi,hdiv⟩ := primeDivisor_properties K (-D) P hP
    exact hs ((primeDivisor_mem_iff K P D hz hm hi).mpr (dvd_neg.mp hdiv))
  have hm := fiber_mobius_shifted_product K (pellet_norm_proved K) p hp hodd
    B v (-W) (-Z) (-D) m S hB hc (by rw [he]; exact hf) (by rw [he]; exact hn)
    (by rw [he]; exact hd) (by rw [he]; rw [map_neg] at hD; linear_combination -hD)
    (neg_ne_zero.mpr hz) hS hs'
  rw [he] at hm
  rw [hm,reflectedScalar,mul_assoc,← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro P hP
  rw [reflected_shift K P D B v W Z p hp hodd (hS P hP),Int.cast_mul]

def goldbachFiberScalar (n j l : ℕ) (T B Q r : Polynomial K) : ℝ :=
  let u := (longBasePoint K (-B) Q T).1
  let v := (longBasePoint K (-B) Q T).2
  let S := longPrimeSet K n l T (-B) Q r
  fiberFamilyScalar K Q u (longD1 K T (-B) Q r) j S *
    (if l ≤ n/2 then mobius K Q else
      reflectedScalar K B v (longD2 K n l T (-B) Q r) (n-longSmallDegree n l) S)

theorem goldbachFiberScalar_abs (n j l : ℕ) (T B Q r : Polynomial K) :
    |goldbachFiberScalar K n j l T B Q r| ≤ 1 := by
  unfold goldbachFiberScalar
  dsimp only
  rw [abs_mul]
  apply mul_le_one₀ (fiberFamilyScalar_abs K _ _ _ _ _) (abs_nonneg _)
  split_ifs
  · exact mobius_abs_le_one K Q
  · exact reflectedScalar_abs K _ _ _ _ _

theorem goldbach_fiber_pointwise (p n j l : ℕ) [CharP K p] (hp : p.Prime) (hodd : p ≠ 2)
    (h B Q r Z : Polynomial K)
    (hh : h ∈ residues K n) (h2 : (2 : K) ≠ 0) (hjl : (j,l) ∈ longDegreeIndices n)
    (hbq : (B,Q) ∈ longEligiblePairs K n j (longSmallDegree n l) (goldbachTarget K n h))
    (hr : r ∈ derivativeValues K (j-longSmallDegree n l))
    (hZ : Z ∈ residues K (fiberDim p (j-longSmallDegree n l)))
    (hz1 : longD1 K (goldbachTarget K n h) (-B) Q r ≠ 0)
    (hz2 : longD2 K n l (goldbachTarget K n h) (-B) Q r ≠ 0) :
    goldbachAffineWeight K n l h B Q
      (longRepresentative K (j-longSmallDegree n l) r+Z^p) =
      goldbachFiberScalar K n j l (goldbachTarget K n h) B Q r *
        longFiberLocalWeight K p n j l hp (goldbachTarget K n h) (-B) Q r Z := by
  classical
  let k := longSmallDegree n l
  let d := j-k
  let T := goldbachTarget K n h
  let u := (longBasePoint K (-B) Q T).1
  let v := (longBasePoint K (-B) Q T).2
  let W0 := longRepresentative K d r
  let W := W0+Z^p
  let S := longPrimeSet K n l T (-B) Q r
  let D1 := longD1 K T (-B) Q r
  let D2 := longD2 K n l T (-B) Q r
  have ht : T ≠ 0 := (goldbach_target_properties K n h hh h2).1
  have hrep := longRepresentative_spec K d r hr
  obtain ⟨hW,hWr⟩ := derivative_fiber_power_point K p d hp W0 Z hrep.1 hZ
  have hder : W.derivative = r := hWr.trans hrep.2
  obtain ⟨hkj,hjn,hQ,hB,hQT,hQu,hBv,hf,hg,_⟩ := goldbach_fiber_data K n j l h B Q W hh hjl hbq hW
  obtain ⟨hfm,hfd⟩ := (mem_monics_iff K j (u+Q*W)).mp hf
  obtain ⟨hgm,hgd⟩ := (mem_monics_iff K (n-k) (v+(-B)*W)).mp hg
  have hfn : 0 < (u+Q*W).natDegree := by omega
  have hgn : 0 < (v+(-B)*W).natDegree := by omega
  have hD1 : Q*(u+Q*W).derivative-Q.derivative*(u+Q*W) = D1 :=
    (numerator_eq_wronskian K Q u W r hder).symm
  have hS := longPrimeSet_good K n l T (-B) Q r
  obtain ⟨hs1,hs2,hst⟩ := longPrimeSet_contains K n l T (-B) Q r
  rw [goldbach_weight_reflection]
  change (if IsCoprime (u+Q*W) T then mobius K (u+Q*W) *
    (if l ≤ n/2 then mobius K Q else mobius K (v+(-B)*W)) else 0) =
    (fiberFamilyScalar K Q u D1 j S *
      (if l ≤ n/2 then mobius K Q else reflectedScalar K B v D2 (n-k) S)) *
      ∏ P ∈ S, fiberLocalAt K P Q (-B) u v T W0 D1 D2 Z p hp
  by_cases hl : l ≤ n/2
  · have hd2 : D2 = 1 := by simp [D2,longD2,hl]
    rw [if_pos hl,if_pos hl,hd2]
    exact fiber_single_pointwise K (pellet_norm_proved K) p hp hodd
      Q (-B) u v T W0 Z D1 j S ht hQT hQ hQu hfm hfn hfd hD1 hz1 hS hs1 hst
  · rw [if_neg hl,if_neg hl]
    have hD2 : (-B)*(v+(-B)*W).derivative-(-B).derivative*(v+(-B)*W) = D2 := by
      unfold D2 longD2
      rw [if_neg hl]
      exact (numerator_eq_wronskian K (-B) v W r hder).symm
    have hfirst := fiber_mobius_shifted_product K (pellet_norm_proved K) p hp hodd
      Q u W0 Z D1 j S hQ hQu hfm hfn hfd hD1 hz1 hS hs1
    have hsecond := reflected_mobius_product K p hp hodd B v W0 Z D2 (n-k) S
      hB hBv hgm hgn hgd hD2 hz2 hS hs2
    have hgate := fiberGate_product K T (u+Q*W) ht S hS hst
    have hprod : (∏ P ∈ S, fiberLocalAt K P Q (-B) u v T W0 D1 D2 Z p hp) =
        (∏ P ∈ S, fiberGate K P T (u+Q*W)) *
          ((∏ P ∈ S,(fiberShiftAt K P D1 Q u W0 Z p hp : ℝ)) *
            ∏ P ∈ S,(fiberShiftAt K P D2 (-B) v W0 Z p hp : ℝ)) := by
      simp_rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro P hP
      exact fiberLocalAt_factor K P Q (-B) u v T W0 D1 D2 Z p hp (hS P hP) hQT
    rw [hprod,← hgate]
    dsimp only [W]
    rw [hfirst,hsecond]
    split_ifs <;> ring

theorem goldbach_fiber_normalized
    (p n j l : ℕ) [CharP K p] (hp : p.Prime) (hodd : p ≠ 2)
    (h B Q r : Polynomial K)
    (hh : h ∈ residues K n) (h2 : (2 : K) ≠ 0) (hjl : (j,l) ∈ longDegreeIndices n)
    (hbq : (B,Q) ∈ longEligiblePairs K n j (longSmallDegree n l) (goldbachTarget K n h))
    (hr : r ∈ derivativeValues K (j-longSmallDegree n l))
    (hz1 : longD1 K (goldbachTarget K n h) (-B) Q r ≠ 0) (hz2 : longD2 K n l (goldbachTarget K n h) (-B) Q r ≠ 0) :
    (derivativeFiber K (j-longSmallDegree n l) r).sum (goldbachAffineWeight K n l h B Q) /
      fieldSize K^fiberDim p (j-longSmallDegree n l) =
        goldbachFiberScalar K n j l (goldbachTarget K n h) B Q r * longRestrictedCharacterMean K p n j l hp (goldbachTarget K n h) (-B) Q r := by
  classical
  let d := j-longSmallDegree n l
  let W0 := longRepresentative K d r
  have hrep := longRepresentative_spec K d r hr
  have he := derivative_fiber_power_sum K p d hp W0 hrep.1 (goldbachAffineWeight K n l h B Q)
  have hr0 : W0.derivative = r := hrep.2
  rw [hr0] at he
  change (derivativeFiber K d r).sum _ / fieldSize K^fiberDim p d = _
  rw [he]
  have hs : (∑ Z ∈ residues K (fiberDim p d), goldbachAffineWeight K n l h B Q (W0+Z^p)) =
      goldbachFiberScalar K n j l (goldbachTarget K n h) B Q r *
        ∑ Z ∈ residues K (fiberDim p d),longFiberLocalWeight K p n j l hp (goldbachTarget K n h) (-B) Q r Z := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro Z hZ
    exact goldbach_fiber_pointwise K p n j l hp hodd h B Q r Z hh h2 hjl hbq hr hZ hz1 hz2
  rw [hs]
  unfold longRestrictedCharacterMean
  change (goldbachFiberScalar K n j l (goldbachTarget K n h) B Q r * _) / _ = _
  ring

end Character

#print axioms goldbach_affine_degrees
#print axioms goldbach_weight_reflection
#print axioms goldbach_fiber_data
#print axioms goldbach_zero_weight
#print axioms goldbach_numerator_degree_sum
#print axioms goldbach_conductor_le
#print axioms reflectedLabel_degree
#print axioms reflectedLabel_uniform
#print axioms reflectedCompleteProduct_bound
#print axioms reflected_multiplicity
#print axioms reflectionSign_abs
#print axioms reflected_shift
#print axioms reflectedScalar_abs
#print axioms reflected_mobius_product
#print axioms goldbachFiberScalar_abs
#print axioms goldbach_fiber_pointwise
#print axioms goldbach_fiber_normalized
end
end TwinGoldFqt
