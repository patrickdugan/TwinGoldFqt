import TwinGoldFqt.FiberPointwise
import TwinGoldFqt.PelletDescent

/-! Arithmetic realization of the actual long-divisor restricted and
complete character averages. The geometry is now stated for these
specific functions, with a fixed scalar constructed from arithmetic. -/
namespace TwinGoldFqt
noncomputable section
attribute [local instance] Classical.propDecidable
open Polynomial
variable (K : Type*) [Field K] [Fintype K]

theorem longPrimeSet_good (n l : ℕ) (h B Q r : Polynomial K) :
    ∀ P ∈ longPrimeSet K n l h B Q r, P.Monic ∧ Irreducible P := by
  classical
  intro P hP
  unfold longPrimeSet at hP
  rcases Finset.mem_union.mp hP with hP | hP
  · rcases Finset.mem_union.mp hP with hP | hP
    · exact ⟨(primeDivisor_properties K _ P hP).1,(primeDivisor_properties K _ P hP).2.1⟩
    · exact ⟨(primeDivisor_properties K _ P hP).1,(primeDivisor_properties K _ P hP).2.1⟩
  · exact ⟨(primeDivisor_properties K _ P hP).1,(primeDivisor_properties K _ P hP).2.1⟩

theorem longPrimeSet_contains (n l : ℕ) (h B Q r : Polynomial K) :
    primeDivisors K (longD1 K h B Q r) ⊆ longPrimeSet K n l h B Q r ∧
    primeDivisors K (longD2 K n l h B Q r) ⊆ longPrimeSet K n l h B Q r ∧
    primeDivisors K h ⊆ longPrimeSet K n l h B Q r := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro P hP
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hP)))
  · intro P hP
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hP)))
  · intro P hP
    exact Finset.mem_union.mpr (Or.inr hP)

/-- Extract the two point conditions before introducing the
computable DecidableEq K required by the quadratic character.
The image and filter use the classical instances of their definitions. -/
theorem derivative_fiber_power_point (p d : ℕ) [CharP K p] (hp : p.Prime)
    (W0 Z : Polynomial K) (hW0 : W0 ∈ monics K d)
    (hZ : Z ∈ residues K (fiberDim p d)) :
    W0+Z^p ∈ monics K d ∧ (W0+Z^p).derivative = W0.derivative := by
  classical
  have hmem : W0+Z^p ∈ derivativeFiber K d W0.derivative := by
    rw [derivative_fiber_powers K p d hp W0 hW0]
    exact Finset.mem_image.mpr ⟨Z,hZ,rfl⟩
  unfold derivativeFiber at hmem
  exact Finset.mem_filter.mp hmem

section Character
variable [DecidableEq K]

def longFiberScalar (n j l : ℕ) (h B Q r : Polynomial K) : ℝ :=
  fiberFamilyScalar K Q (longBasePoint K B Q h).1
    (longD1 K h B Q r) j (longPrimeSet K n l h B Q r) *
    (if l ≤ n/2 then mobius K Q else
      fiberFamilyScalar K B (longBasePoint K B Q h).2
        (longD2 K n l h B Q r) (n-longSmallDegree n l) (longPrimeSet K n l h B Q r))

theorem longFiberScalar_abs (n j l : ℕ) (h B Q r : Polynomial K) :
    |longFiberScalar K n j l h B Q r| ≤ 1 := by
  classical
  unfold longFiberScalar
  rw [abs_mul]
  have hfirst := fiberFamilyScalar_abs K Q (longBasePoint K B Q h).1
    (longD1 K h B Q r) j (longPrimeSet K n l h B Q r)
  have hsecond : |if l ≤ n/2 then mobius K Q else
      fiberFamilyScalar K B (longBasePoint K B Q h).2
        (longD2 K n l h B Q r) (n-longSmallDegree n l) (longPrimeSet K n l h B Q r)| ≤ 1 := by
    split_ifs
    · exact mobius_abs_le_one K Q
    · exact fiberFamilyScalar_abs K B (longBasePoint K B Q h).2
        (longD2 K n l h B Q r) (n-longSmallDegree n l) (longPrimeSet K n l h B Q r)
  exact (mul_le_mul hfirst hsecond (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)).trans (by norm_num)

def longFiberLocalWeight (p n j l : ℕ) [CharP K p] (hp : p.Prime)
    (h B Q r Z : Polynomial K) : ℝ :=
  ∏ P ∈ longPrimeSet K n l h B Q r,
    fiberLocalAt K P Q B (longBasePoint K B Q h).1 (longBasePoint K B Q h).2
      h (longRepresentative K (j-longSmallDegree n l) r)
      (longD1 K h B Q r) (longD2 K n l h B Q r) Z p hp

/-- Specialize both generic pointwise identities to the actual
long divisor family, with its precise degrees and exclusions. -/
theorem long_fiber_pointwise
    (pellet : PelletIdentity K (normResultant K))
    (p n j l : ℕ) [CharP K p] (hp : p.Prime) (hodd : p ≠ 2)
    (h B Q r Z : Polynomial K)
    (hh : admissible K n h) (hjl : (j,l) ∈ longDegreeIndices n)
    (hbq : (B,Q) ∈ longEligiblePairs K n j (longSmallDegree n l) h)
    (hr : r ∈ derivativeValues K (j-longSmallDegree n l))
    (hZ : Z ∈ residues K (fiberDim p (j-longSmallDegree n l)))
    (hz1 : longD1 K h B Q r ≠ 0) (hz2 : longD2 K n l h B Q r ≠ 0) :
    longAffineWeight K n l h B Q
      (longRepresentative K (j-longSmallDegree n l) r+Z^p) =
        longFiberScalar K n j l h B Q r * longFiberLocalWeight K p n j l hp h B Q r Z := by
  classical
  let k := longSmallDegree n l
  let d := j-k
  let u := (longBasePoint K B Q h).1
  let v := (longBasePoint K B Q h).2
  let W0 := longRepresentative K d r
  let W := W0+Z^p
  let S := longPrimeSet K n l h B Q r
  have hjl' := Finset.mem_product.mp hjl
  have hj := Finset.mem_filter.mp hjl'.1
  have hjn : j ≤ n := by have := Finset.mem_range.mp hj.1; omega
  have hln : l ≤ n := by have := Finset.mem_range.mp hjl'.2; omega
  have hkj := (long_case_degree n j k hjn hj.2 (longSmallDegree_le n l hln)).1
  have hb := Finset.mem_filter.mp hbq
  have hm := Finset.mem_product.mp hb.1
  obtain ⟨hBh,hQh,hBQ⟩ := hb.2
  obtain ⟨hQm,hQd⟩ := (mem_monics_iff K k Q).mp hm.2
  have hBm := ((mem_monics_iff K (n-j) B).mp hm.1).1
  have hbase := longBasePoint_spec K B Q h hQm hBQ
  rw [hQd] at hbase
  have hrep := longRepresentative_spec K d r hr
  have hW0 : W0 ∈ monics K d := hrep.1
  have hr0 : W0.derivative = r := hrep.2
  obtain ⟨hW,hWr⟩ := derivative_fiber_power_point K p d hp W0 Z hW0 hZ
  rw [hr0] at hWr
  have hdeg := long_affine_degrees K n j k B Q h u v W hm.1 hm.2
    hbase.1 hjn hkj hh.2 hbase.2 hW
  obtain ⟨hf,hfd⟩ := (mem_monics_iff K j (u+Q*W)).mp hdeg.1
  obtain ⟨hg,hgd⟩ := (mem_monics_iff K (n-k) (v+B*W)).mp hdeg.2
  have hfn : 0 < (u+Q*W).natDegree := by omega
  have hgn : 0 < (v+B*W).natDegree := by omega
  have hcop := affine_coprime_coefficients K B Q h u v 0 hBh hQh hbase.2
  have hQu : IsCoprime Q u := by simpa using hcop.1.symm
  have hBv : IsCoprime B v := by simpa using hcop.2.symm
  have hD1 : Q*(u+Q*W).derivative-Q.derivative*(u+Q*W) = longD1 K h B Q r :=
    (numerator_eq_wronskian K Q u W r hWr).symm
  have hS : ∀ P ∈ S, P.Monic ∧ Irreducible P := longPrimeSet_good K n l h B Q r
  obtain ⟨hs1,hs2,hsh⟩ := longPrimeSet_contains K n l h B Q r
  by_cases hl : l ≤ n/2
  · have hd2 : longD2 K n l h B Q r = 1 := by simp [longD2,hl]
    have he := fiber_single_pointwise K pellet p hp hodd
      Q B u v h W0 Z (longD1 K h B Q r) j S hh.1 hQh hQm hQu
      hf hfn hfd hD1 hz1 hS hs1 hsh
    simpa only [longAffineWeight,longSecondWeight,longFiberScalar,longFiberLocalWeight,
      if_pos hl,hd2] using he
  · have hD2 : B*(v+B*W).derivative-B.derivative*(v+B*W) = longD2 K n l h B Q r := by
      rw [longD2,if_neg hl]
      exact (numerator_eq_wronskian K B v W r hWr).symm
    have he := fiber_pair_pointwise K pellet p hp hodd
      Q B u v h W0 Z (longD1 K h B Q r) (longD2 K n l h B Q r)
      j (n-k) S hh.1 hQh hQm hBm hQu hBv hf hg hfn hgn hfd hgd hD1 hD2
      hz1 hz2 hS hs1 hs2 hsh
    simpa only [longAffineWeight,longSecondWeight,longFiberScalar,longFiberLocalWeight,
      if_neg hl] using he

def longRestrictedCharacterMean (p n j l : ℕ) [CharP K p] (hp : p.Prime)
    (h B Q r : Polynomial K) : ℝ :=
  (∑ Z ∈ residues K (fiberDim p (j-longSmallDegree n l)),
      longFiberLocalWeight K p n j l hp h B Q r Z) /
    fieldSize K^fiberDim p (j-longSmallDegree n l)

/-- Exact normalized restricted trace, with a fixed arithmetic
scalar and the actual degree-bounded residue space. -/
theorem long_fiber_normalized
    (pellet : PelletIdentity K (normResultant K))
    (p n j l : ℕ) [CharP K p] (hp : p.Prime) (hodd : p ≠ 2)
    (h B Q r : Polynomial K)
    (hh : admissible K n h) (hjl : (j,l) ∈ longDegreeIndices n)
    (hbq : (B,Q) ∈ longEligiblePairs K n j (longSmallDegree n l) h)
    (hr : r ∈ derivativeValues K (j-longSmallDegree n l))
    (hz1 : longD1 K h B Q r ≠ 0) (hz2 : longD2 K n l h B Q r ≠ 0) :
    (derivativeFiber K (j-longSmallDegree n l) r).sum (longAffineWeight K n l h B Q) /
      fieldSize K^fiberDim p (j-longSmallDegree n l) =
        longFiberScalar K n j l h B Q r * longRestrictedCharacterMean K p n j l hp h B Q r := by
  classical
  let d := j-longSmallDegree n l
  let W0 := longRepresentative K d r
  have hrep := longRepresentative_spec K d r hr
  have he := derivative_fiber_power_sum K p d hp W0 hrep.1 (longAffineWeight K n l h B Q)
  have hr0 : W0.derivative = r := hrep.2
  rw [hr0] at he
  change (derivativeFiber K d r).sum _ / fieldSize K^fiberDim p d = _
  rw [he]
  have hs : (∑ Z ∈ residues K (fiberDim p d), longAffineWeight K n l h B Q (W0+Z^p)) =
      longFiberScalar K n j l h B Q r *
        ∑ Z ∈ residues K (fiberDim p d),longFiberLocalWeight K p n j l hp h B Q r Z := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro Z hZ
    exact long_fiber_pointwise K pellet p n j l hp hodd h B Q r Z hh hjl hbq hr hZ hz1 hz2
  rw [hs]
  unfold longRestrictedCharacterMean
  change (longFiberScalar K n j l h B Q r * _) / _ = _
  ring

local instance exactFiberResidueFintype (P : Polynomial K) [Fact P.Monic] :
    Fintype (AdjoinRoot P) := quotientFintype K P Fact.out
local instance exactFiberResidueDecidableEq (P : Polynomial K) :
    DecidableEq (AdjoinRoot P) := Classical.decEq _

/-- The very same local function on an arbitrary residue element;
it is defined before restricting to a polynomial Z. -/
def longLocalResidueFunction (p n j l : ℕ) [CharP K p] (hp : p.Prime)
    (h B Q r : Polynomial K) (P : ↥(longPrimeSet K n l h B Q r))
    (x : AdjoinRoot P.val) : ℝ := by
  classical
  have hP := longPrimeSet_good K n l h B Q r P.val P.property
  letI : Fact P.val.Monic := ⟨hP.1⟩
  letI : Fact (Irreducible P.val) := ⟨hP.2⟩
  let u := (longBasePoint K B Q h).1
  let v := (longBasePoint K B Q h).2
  let W0 := longRepresentative K (j-longSmallDegree n l) r
  exact (localWeight (AdjoinRoot P.val)
    (residueShiftRoot K P.val Q u W0 p hp)
    (residueShiftRoot K P.val B v W0 p hp)
    (localExponent K (longD1 K h B Q r) Q P.val)
    (localExponent K (longD2 K n l h B Q r) B P.val)
    (if P.val ∣ h then some (residueShiftRoot K P.val Q u W0 p hp) else none) x : ℝ)

theorem longLocalResidueFunction_mk (p n j l : ℕ) [CharP K p] (hp : p.Prime)
    (h B Q r Z : Polynomial K) (P : ↥(longPrimeSet K n l h B Q r)) :
    longLocalResidueFunction K p n j l hp h B Q r P (AdjoinRoot.mk P.val Z) =
      fiberLocalAt K P.val Q B (longBasePoint K B Q h).1 (longBasePoint K B Q h).2
        h (longRepresentative K (j-longSmallDegree n l) r)
        (longD1 K h B Q r) (longD2 K n l h B Q r) Z p hp := by
  classical
  unfold longLocalResidueFunction fiberLocalAt
  rw [dif_pos (longPrimeSet_good K n l h B Q r P.val P.property)] <;> rfl

def longCompleteCharacterMean (p n j l : ℕ) [CharP K p] (hp : p.Prime)
    (h B Q r : Polynomial K) : ℝ :=
  completeQuotientMean K (longPrimeSet K n l h B Q r) (longPrimeSet_good K n l h B Q r)
    (longLocalResidueFunction K p n j l hp h B Q r)

/-- The full quotient average is the concrete product of local means
already used in the conductor bound. -/
theorem long_complete_character_mean (p n j l : ℕ) [CharP K p] (hp : p.Prime)
    (h B Q r : Polynomial K) :
    longCompleteCharacterMean K p n j l hp h B Q r = actualCompleteProduct K p n j l hp h B Q r := by
  classical
  let S := longPrimeSet K n l h B Q r
  let F : Polynomial K → ℝ := fun P =>
    completeMeanAt K P Q B (longBasePoint K B Q h).1 (longBasePoint K B Q h).2
      h (longRepresentative K (j-longSmallDegree n l) r)
      (longD1 K h B Q r) (longD2 K n l h B Q r) p hp
  unfold longCompleteCharacterMean
  rw [completeQuotientMean_eq_product]
  calc
    _ = ∏ P : S,F P.val := by
      unfold completeProductMean
      apply Finset.prod_congr rfl
      intro P _
      dsimp only [F]
      unfold completeMeanAt
      rw [dif_pos (longPrimeSet_good K n l h B Q r P.val P.property)]
      rfl
    _ = ∏ P ∈ S,F P := Finset.prod_attach S F
    _ = _ := rfl

/-- Restriction of the complete quotient function to the low degree
polynomials is exactly the product used on the derivative fiber. -/
theorem long_character_weight_CRT (p n j l : ℕ) [CharP K p] (hp : p.Prime)
    (h B Q r Z : Polynomial K) :
    longFiberLocalWeight K p n j l hp h B Q r Z =
      ∏ P : ↥(longPrimeSet K n l h B Q r),
        longLocalResidueFunction K p n j l hp h B Q r P
          (completeCRT K (longPrimeSet K n l h B Q r) (longPrimeSet_good K n l h B Q r)
            (AdjoinRoot.mk (completeModulus K (longPrimeSet K n l h B Q r)) Z) P) := by
  classical
  let S := longPrimeSet K n l h B Q r
  let F : Polynomial K → ℝ := fun P =>
    fiberLocalAt K P Q B (longBasePoint K B Q h).1 (longBasePoint K B Q h).2
      h (longRepresentative K (j-longSmallDegree n l) r)
      (longD1 K h B Q r) (longD2 K n l h B Q r) Z p hp
  calc
    _ = ∏ P : S,F P.val := (Finset.prod_attach S F).symm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro P _
      rw [completeCRT_mk]
      exact (longLocalResidueFunction_mk K p n j l hp h B Q r Z P).symm

/-- The remaining geometric packet is explicitly for the unscaled
character function on the low degree space and complete quotient.
The scalar is supplied by the arithmetic theorem. -/
structure RegularFiberCharacterGeometry (p n j l : ℕ) [CharP K p] (hp : p.Prime)
    (h B Q r : Polynomial K) where
  a : ℕ → ℝ
  b : ℕ → ℝ
  matchLow : ∀ i ∈ Finset.range (longPunctureCount K n l h B Q r+1),
    i < fiberDim p (j-longSmallDegree n l)-1 → a i = b i
  weightA : ∀ i ∈ Finset.range (longPunctureCount K n l h B Q r+1),
    |a i| ≤ (Nat.choose (longPunctureCount K n l h B Q r) i : ℝ) *
      (1/Real.sqrt (fieldSize K))^i
  weightB : ∀ i ∈ Finset.range (longPunctureCount K n l h B Q r+1),
    |b i| ≤ (Nat.choose (longPunctureCount K n l h B Q r) i : ℝ) *
      (1/Real.sqrt (fieldSize K))^i
  restrictedTrace : (Finset.range (longPunctureCount K n l h B Q r+1)).sum a =
    longRestrictedCharacterMean K p n j l hp h B Q r
  fullTrace : (Finset.range (longPunctureCount K n l h B Q r+1)).sum b =
    longCompleteCharacterMean K p n j l hp h B Q r

/-- Conditional on the actual geometric packet, the old trace data
are constructed, including the fixed scalar and both evaluations. -/
def regular_trace_of_character_geometry
    (pellet : PelletIdentity K (normResultant K))
    (p n j l : ℕ) [CharP K p] (hp : p.Prime) (hodd : p ≠ 2)
    (h B Q r : Polynomial K)
    (hh : admissible K n h) (hjl : (j,l) ∈ longDegreeIndices n)
    (hbq : (B,Q) ∈ longEligiblePairs K n j (longSmallDegree n l) h)
    (hr : r ∈ derivativeValues K (j-longSmallDegree n l))
    (hz1 : longD1 K h B Q r ≠ 0) (hz2 : longD2 K n l h B Q r ≠ 0)
    (T : RegularFiberCharacterGeometry K p n j l hp h B Q r) :
    RegularFiberTrace K p n j l hp h B Q r := by
  let c := longFiberScalar K n j l h B Q r
  have hc : |c| ≤ 1 := longFiberScalar_abs K n j l h B Q r
  refine ⟨fun i => c*T.a i,fun i => c*T.b i,c,hc,?_,?_,?_,?_,?_⟩
  · intro i hi hlow
    exact congrArg (fun x : ℝ => c*x) (T.matchLow i hi hlow)
  · intro i hi
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hc (abs_nonneg _)).trans
      (by simpa only [one_mul] using T.weightA i hi)
  · intro i hi
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hc (abs_nonneg _)).trans
      (by simpa only [one_mul] using T.weightB i hi)
  · rw [← Finset.mul_sum,T.fullTrace,long_complete_character_mean]
  · rw [← Finset.mul_sum,T.restrictedTrace]
    exact (long_fiber_normalized K pellet p n j l hp hodd h B Q r hh hjl hbq hr hz1 hz2).symm

def RegularLongCharacterGeometryInput (p : ℕ) [CharP K p] (hp : p.Prime) : Prop :=
  ∀ n h, admissible K n h →
    ∀ j l, (j,l) ∈ longDegreeIndices n →
    ∀ B Q, (B,Q) ∈ longEligiblePairs K n j (longSmallDegree n l) h →
    ∀ r ∈ derivativeValues K (j-longSmallDegree n l),
    longD1 K h B Q r ≠ 0 → longD2 K n l h B Q r ≠ 0 →
    Nonempty (RegularFiberCharacterGeometry K p n j l hp h B Q r)

/-- Uses the proposed Pellet proof and the arithmetic construction;
the remaining input is only the geometric comparison of the
specified character function. -/
theorem regularLongTrace_of_character_geometry (p : ℕ) [CharP K p]
    (hp : p.Prime) (hodd : p ≠ 2) (H : RegularLongCharacterGeometryInput K p hp) :
    RegularLongTraceInput K p hp := by
  intro n h hh j l hjl B Q hbq r hr hz1 hz2
  obtain ⟨T⟩ := H n h hh j l hjl B Q hbq r hr hz1 hz2
  exact ⟨regular_trace_of_character_geometry K (pellet_norm_proved K)
    p n j l hp hodd h B Q r hh hjl hbq hr hz1 hz2 T⟩

end Character

#print axioms derivative_fiber_power_point
#print axioms longPrimeSet_good
#print axioms longPrimeSet_contains
#print axioms longFiberScalar_abs
#print axioms long_fiber_pointwise
#print axioms long_fiber_normalized
#print axioms longLocalResidueFunction_mk
#print axioms long_complete_character_mean
#print axioms long_character_weight_CRT
#print axioms regular_trace_of_character_geometry
#print axioms regularLongTrace_of_character_geometry
end
end TwinGoldFqt
