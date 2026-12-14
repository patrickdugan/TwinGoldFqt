import TwinGoldFqt.PelletLocalTransport
import TwinGoldFqt.EulerMajorant
import TwinGoldFqt.FiberRealization

/-! Arithmetic realization of the restricted trace on a derivative
fiber. The representative is the actual polynomial W0, rather than
the derivative label. All powers, constants and shift exclusions are
retained. Pellet remains an explicit input in this independent module. -/
namespace TwinGoldFqt
noncomputable section
attribute [local instance] Classical.propDecidable
open Polynomial UniqueFactorizationMonoid
variable (K : Type*) [Field K] [Fintype K]

theorem fiber_residue_map (e : K →+* K) (d : ℕ) (Z : Polynomial K)
    (hZ : Z ∈ residues K d) : Z.map e ∈ residues K d := by
  apply (mem_residues_iff K d _).mpr
  intro i hi
  rw [Polynomial.coeff_map,(mem_residues_iff K d Z).mp hZ i hi,map_zero]

/-- In a finite field the expanded kernel is precisely the set of
pth powers of degree-bounded polynomials. -/
theorem derivative_kernel_powers (p d : ℕ) [CharP K p] (hp : p.Prime) :
    derivativeKernel K d =
      (residues K (fiberDim p d)).image (fun Z => Z^p) := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  rw [derivative_kernel_image K p d hp.pos]
  unfold expandedResidues
  ext a
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨Z,hZ,rfl⟩
    exact ⟨Z.map (frobeniusEquiv K p).symm,
      fiber_residue_map K (frobeniusEquiv K p).symm _ Z hZ,
      (polynomial_expand_eq K p Z).symm⟩
  · rintro ⟨Z,hZ,rfl⟩
    refine ⟨Z.map (frobenius K p),fiber_residue_map K (frobenius K p) _ Z hZ,?_⟩
    rw [← Polynomial.map_expand,Polynomial.map_frobenius_expand]

theorem derivative_fiber_powers (p d : ℕ) [CharP K p] (hp : p.Prime)
    (W0 : Polynomial K) (hW0 : W0 ∈ monics K d) :
    derivativeFiber K d W0.derivative =
      (residues K (fiberDim p d)).image (fun Z => W0+Z^p) := by
  rw [derivative_fiber_translate K d W0 hW0,translatedKernel,
    derivative_kernel_powers K p d hp,Finset.image_image]
  rfl

/-- Exact reindexing of the restricted sum, with no multiplicity loss. -/
theorem derivative_fiber_power_sum (p d : ℕ) [CharP K p] (hp : p.Prime)
    (W0 : Polynomial K) (hW0 : W0 ∈ monics K d) (w : Polynomial K → ℝ) :
    (derivativeFiber K d W0.derivative).sum w =
      ∑ Z ∈ residues K (fiberDim p d), w (W0+Z^p) := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  rw [derivative_fiber_powers K p d hp W0 hW0]
  apply Finset.sum_image
  intro a _ b _ he
  exact frobenius_inj (Polynomial K) p (add_left_cancel he)

/-- Coprimality with an arbitrary nonzero h, including nonmonic
and repeated factors, is a condition on the distinct prime set. -/
theorem coprime_iff_no_prime (g h : Polynomial K) (hh : h ≠ 0) :
    IsCoprime g h ↔ ∀ P ∈ primeDivisors K h, ¬ P ∣ g := by
  classical
  constructor
  · intro hc P hP hd
    have hp := primeDivisor_properties K h P hP
    exact hp.2.1.not_isUnit (hc.isUnit_of_dvd' hd hp.2.2)
  · intro hc
    have hprod : IsCoprime g (∏ P ∈ primeDivisors K h,
        P^factorMultiplicity K h P) := by
      apply IsCoprime.prod_right
      intro P hP
      have hprime : IsCoprime P g ∨ P ∣ g :=
        (primeDivisor_properties K h P hP).2.1.isCoprime_or_dvd g
      exact (hprime.resolve_right (hc P hP)).symm.pow_right
    have hC : IsCoprime g (Polynomial.C h.leadingCoeff) := by
      refine ⟨0,Polynomial.C h.leadingCoeff⁻¹,?_⟩
      rw [zero_mul,zero_add,← map_mul,
        inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hh),map_one]
    have he := factor_product K h
    rw [factorSupport_eq_primeDivisors K h hh] at he
    exact he ▸ hC.mul_right hprod

def fiberGate (P h f : Polynomial K) : ℝ :=
  if P ∣ h ∧ P ∣ f then 0 else 1

/-- The actual coprimality exclusion is exactly a finite product
of zero-one gates, over any prime set containing the shift factors. -/
theorem fiberGate_product (h f : Polynomial K) (hh : h ≠ 0)
    (S : Finset (Polynomial K)) (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    (hs : primeDivisors K h ⊆ S) :
    (if IsCoprime f h then (1:ℝ) else 0) =
      ∏ P ∈ S, fiberGate K P h f := by
  classical
  by_cases hc : IsCoprime f h
  · rw [if_pos hc]
    symm
    apply Finset.prod_eq_one
    intro P hP
    unfold fiberGate
    rw [if_neg]
    rintro ⟨hd,hf⟩
    exact ((coprime_iff_no_prime K f h hh).mp hc P
      ((primeDivisor_mem_iff K P h hh (hS P hP).1 (hS P hP).2).mpr hd)) hf
  · rw [if_neg hc]
    obtain ⟨P,hP,hd⟩ : ∃ P ∈ primeDivisors K h, P ∣ f := by
      by_contra! hn
      exact hc ((coprime_iff_no_prime K f h hh).mpr hn)
    symm
    exact Finset.prod_eq_zero (hs hP)
      (if_pos ⟨(primeDivisor_properties K h P hP).2.2,hd⟩)

section Local
variable [DecidableEq K]

local instance fiberResidueFintype (P : Polynomial K) [Fact P.Monic] :
    Fintype (AdjoinRoot P) := quotientFintype K P Fact.out
local instance fiberResidueDecidableEq (P : Polynomial K) :
    DecidableEq (AdjoinRoot P) := Classical.decEq _

def fiberScalarAt (P A u : Polynomial K) : ℤ := by
  classical
  exact if h : P.Monic ∧ Irreducible P then
    letI : Fact P.Monic := ⟨h.1⟩
    letI : Fact (Irreducible P) := ⟨h.2⟩
    localAffineScalar K P A u
  else 1

def fiberShiftAt (P D A u W0 Z : Polynomial K)
    (p : ℕ) [CharP K p] (hp : p.Prime) : ℤ := by
  classical
  exact if h : P.Monic ∧ Irreducible P then
    letI : Fact P.Monic := ⟨h.1⟩
    letI : Fact (Irreducible P) := ⟨h.2⟩
    quadraticChar (AdjoinRoot P)
      (AdjoinRoot.mk P Z-residueShiftRoot K P A u W0 p hp)^localExponent K D A P
  else 1

theorem fiberScalarAt_abs (P A u : Polynomial K) :
    |fiberScalarAt K P A u| ≤ 1 := by
  classical
  unfold fiberScalarAt
  split_ifs with h
  · letI : Fact P.Monic := ⟨h.1⟩
    letI : Fact (Irreducible P) := ⟨h.2⟩
    exact localAffineScalar_abs K P A u
  · norm_num

theorem fiber_norm_character_at (P D A u W0 Z : Polynomial K)
    (p : ℕ) [CharP K p] (hp : p.Prime) (hodd : p%2=1)
    (hP : P.Monic ∧ Irreducible P) :
    (normLocalCharacter K P (u+A*(W0+Z^p)))^factorMultiplicity K D P =
      (fiberScalarAt K P A u)^factorMultiplicity K D P *
        fiberShiftAt K P D A u W0 Z p hp := by
  classical
  unfold normLocalCharacter fiberScalarAt fiberShiftAt
  rw [dif_pos hP,dif_pos hP,dif_pos hP]
  letI : Fact P.Monic := ⟨hP.1⟩
  letI : Fact (Irreducible P) := ⟨hP.2⟩
  exact local_affine_character_normalized K P D A u W0 Z p hp hodd

def fiberFamilyScalar (A u D : Polynomial K) (n : ℕ)
    (S : Finset (Polynomial K)) : ℝ :=
  ((-1 : ℝ)^n * (quadraticChar K
    ((-1 : K)^(n*(n-1)/2)*familyResultantScalar K (normResultant K) A u D n) : ℝ)) *
    ((quadraticChar K D.leadingCoeff : ℝ)^n *
      ∏ P ∈ S, (fiberScalarAt K P A u : ℝ)^factorMultiplicity K D P)

theorem fiberFamilyScalar_abs (A u D : Polynomial K) (n : ℕ)
    (S : Finset (Polynomial K)) :
    |fiberFamilyScalar K A u D n S| ≤ 1 := by
  classical
  have hχ (a : K) : |(quadraticChar K a : ℝ)| ≤ 1 := by
    exact_mod_cast quadratic_abs_le_one K a
  have hc (P : Polynomial K) : |(fiberScalarAt K P A u : ℝ)| ≤ 1 := by
    exact_mod_cast fiberScalarAt_abs K P A u
  have hp : |∏ P ∈ S, (fiberScalarAt K P A u : ℝ)^factorMultiplicity K D P| ≤ 1 := by
    rw [Finset.abs_prod]
    apply Finset.prod_le_one₀
    · intro P _
      exact abs_nonneg _
    · intro P _
      rw [abs_pow]
      simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hc P) (factorMultiplicity K D P)
  have hlead : |(quadraticChar K D.leadingCoeff : ℝ)|^n ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hχ D.leadingCoeff) n
  unfold fiberFamilyScalar
  simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  have h₂ := mul_le_mul hlead hp (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
  exact (mul_le_mul (hχ _) (by simpa only [one_mul] using h₂)
    (mul_nonneg (pow_nonneg (abs_nonneg _) _) (abs_nonneg _)) (by norm_num : (0:ℝ) ≤ 1)).trans (by norm_num)

/-- One affine Mobius factor is a fixed real scalar times the
product of normalized local characters. S can also contain primes
from the other numerator and the shift. -/
theorem fiber_mobius_shifted_product
    (pellet : PelletIdentity K (normResultant K))
    (p : ℕ) [CharP K p] (hp : p.Prime) (hodd : p ≠ 2)
    (A u W0 Z D : Polynomial K) (n : ℕ) (S : Finset (Polynomial K))
    (hA : A.Monic) (hc : IsCoprime A u)
    (hfm : (u+A*(W0+Z^p)).Monic) (hn : 0 < (u+A*(W0+Z^p)).natDegree)
    (hdeg : (u+A*(W0+Z^p)).natDegree = n)
    (hD : A*(u+A*(W0+Z^p)).derivative-A.derivative*(u+A*(W0+Z^p))=D)
    (hD0 : D ≠ 0) (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    (hs : primeDivisors K D ⊆ S) :
    mobius K (u+A*(W0+Z^p)) =
      fiberFamilyScalar K A u D n S *
        ∏ P ∈ S, (fiberShiftAt K P D A u W0 Z p hp : ℝ) := by
  classical
  let f := u+A*(W0+Z^p)
  have hodd' : p%2=1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact (hodd h).elim
    · exact h
  have he : (∏ P ∈ primeDivisors K D,
      (normLocalCharacter K P f : ℝ)^factorMultiplicity K D P) =
      ∏ P ∈ S, (normLocalCharacter K P f : ℝ)^factorMultiplicity K D P := by
    apply Finset.prod_subset hs
    intro P _ hP
    rw [multiplicity_zero_of_not_mem K D P hD0 hP,pow_zero]
  have hprod : (∏ P ∈ S,
      (normLocalCharacter K P f : ℝ)^factorMultiplicity K D P) =
      (∏ P ∈ S,(fiberScalarAt K P A u : ℝ)^factorMultiplicity K D P) *
        ∏ P ∈ S,(fiberShiftAt K P D A u W0 Z p hp : ℝ) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro P hP
    exact_mod_cast fiber_norm_character_at K P D A u W0 Z p hp hodd' (hS P hP)
  change mobius K f = _
  rw [family_mobius_norm_local K pellet p hp hodd A u (W0+Z^p) f D n
    hA hc hfm hn hdeg rfl hD hD0,he,hprod]
  unfold fiberFamilyScalar
  ring

/-- The actual shift gate is the puncture at the first affine root.
The coprimality of Q and h prevents a coefficient-zero exception. -/
theorem fiber_gate_at_residue (P Q u h W0 Z : Polynomial K)
    [Fact P.Monic] [Fact (Irreducible P)]
    (p : ℕ) [CharP K p] (hp : p.Prime) (hQ : IsCoprime Q h) :
    fiberGate K P h (u+Q*(W0+Z^p)) =
      if (if P ∣ h then some (residueShiftRoot K P Q u W0 p hp) else none) =
          some (AdjoinRoot.mk P Z) then 0 else 1 := by
  classical
  by_cases hd : P ∣ h
  · have hPQ : ¬ P ∣ Q := fun hP =>
      (Fact.out : Irreducible P).not_isUnit (hQ.isUnit_of_dvd' hP hd)
    have he : P ∣ u+Q*(W0+Z^p) ↔
        AdjoinRoot.mk P Z = residueShiftRoot K P Q u W0 p hp := by
      rw [← AdjoinRoot.mk_eq_zero,map_add,map_mul,map_add,map_pow]
      exact residue_affine_zero_iff K P Q u W0 p hp hPQ _
    unfold fiberGate
    simp only [hd,true_and,if_true,Option.some.injEq]
    rw [he]
    by_cases hz : AdjoinRoot.mk P Z = residueShiftRoot K P Q u W0 p hp
    · simp [hz]
    · simp [hz,Ne.symm hz]
  · simp [fiberGate,hd]

/-- The local arithmetic function which is averaged by familyLocalMean. -/
def fiberLocalAt (P Q B u v h W0 D1 D2 Z : Polynomial K)
    (p : ℕ) [CharP K p] (hp : p.Prime) : ℝ := by
  classical
  exact if hP : P.Monic ∧ Irreducible P then
    letI : Fact P.Monic := ⟨hP.1⟩
    letI : Fact (Irreducible P) := ⟨hP.2⟩
    (localWeight (AdjoinRoot P) (residueShiftRoot K P Q u W0 p hp)
      (residueShiftRoot K P B v W0 p hp)
      (localExponent K D1 Q P) (localExponent K D2 B P)
      (if P ∣ h then some (residueShiftRoot K P Q u W0 p hp) else none)
      (AdjoinRoot.mk P Z) : ℝ)
  else 1

theorem fiberLocalAt_factor (P Q B u v h W0 D1 D2 Z : Polynomial K)
    (p : ℕ) [CharP K p] (hp : p.Prime)
    (hP : P.Monic ∧ Irreducible P) (hQ : IsCoprime Q h) :
    fiberLocalAt K P Q B u v h W0 D1 D2 Z p hp =
      fiberGate K P h (u+Q*(W0+Z^p)) *
      ((fiberShiftAt K P D1 Q u W0 Z p hp : ℝ) *
        (fiberShiftAt K P D2 B v W0 Z p hp : ℝ)) := by
  classical
  unfold fiberLocalAt fiberShiftAt
  rw [dif_pos hP,dif_pos hP,dif_pos hP]
  letI : Fact P.Monic := ⟨hP.1⟩
  letI : Fact (Irreducible P) := ⟨hP.2⟩
  rw [fiber_gate_at_residue K P Q u h W0 Z p hp hQ]
  unfold localWeight
  split_ifs <;> push_cast <;> ring

/-- Both affine factors and the shift exclusion, with one fixed
scalar and the exact local functions used in the complete means. -/
theorem fiber_pair_pointwise
    (pellet : PelletIdentity K (normResultant K))
    (p : ℕ) [CharP K p] (hp : p.Prime) (hodd : p ≠ 2)
    (Q B u v h W0 Z D1 D2 : Polynomial K) (n1 n2 : ℕ)
    (S : Finset (Polynomial K))
    (hh : h ≠ 0) (hQh : IsCoprime Q h)
    (hQ : Q.Monic) (hB : B.Monic)
    (hQu : IsCoprime Q u) (hBv : IsCoprime B v)
    (h1 : (u+Q*(W0+Z^p)).Monic) (h2 : (v+B*(W0+Z^p)).Monic)
    (hn1 : 0 < (u+Q*(W0+Z^p)).natDegree)
    (hn2 : 0 < (v+B*(W0+Z^p)).natDegree)
    (hd1 : (u+Q*(W0+Z^p)).natDegree=n1)
    (hd2 : (v+B*(W0+Z^p)).natDegree=n2)
    (hD1 : Q*(u+Q*(W0+Z^p)).derivative-Q.derivative*(u+Q*(W0+Z^p))=D1)
    (hD2 : B*(v+B*(W0+Z^p)).derivative-B.derivative*(v+B*(W0+Z^p))=D2)
    (hD10 : D1 ≠ 0) (hD20 : D2 ≠ 0)
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    (hs1 : primeDivisors K D1 ⊆ S) (hs2 : primeDivisors K D2 ⊆ S)
    (hsh : primeDivisors K h ⊆ S) :
    (if IsCoprime (u+Q*(W0+Z^p)) h then
      mobius K (u+Q*(W0+Z^p))*mobius K (v+B*(W0+Z^p)) else 0) =
      (fiberFamilyScalar K Q u D1 n1 S*fiberFamilyScalar K B v D2 n2 S) *
        ∏ P ∈ S, fiberLocalAt K P Q B u v h W0 D1 D2 Z p hp := by
  classical
  have hgate := fiberGate_product K h (u+Q*(W0+Z^p)) hh S hS hsh
  have hfirst := fiber_mobius_shifted_product K pellet p hp hodd
    Q u W0 Z D1 n1 S hQ hQu h1 hn1 hd1 hD1 hD10 hS hs1
  have hsecond := fiber_mobius_shifted_product K pellet p hp hodd
    B v W0 Z D2 n2 S hB hBv h2 hn2 hd2 hD2 hD20 hS hs2
  have hprod : (∏ P ∈ S, fiberLocalAt K P Q B u v h W0 D1 D2 Z p hp) =
      (∏ P ∈ S, fiberGate K P h (u+Q*(W0+Z^p))) *
        ((∏ P ∈ S,(fiberShiftAt K P D1 Q u W0 Z p hp : ℝ)) *
          ∏ P ∈ S,(fiberShiftAt K P D2 B v W0 Z p hp : ℝ)) := by
    simp_rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro P hP
    exact fiberLocalAt_factor K P Q B u v h W0 D1 D2 Z p hp (hS P hP) hQh
  have he : (if IsCoprime (u+Q*(W0+Z^p)) h then
      mobius K (u+Q*(W0+Z^p))*mobius K (v+B*(W0+Z^p)) else 0) =
      (if IsCoprime (u+Q*(W0+Z^p)) h then (1:ℝ) else 0) *
        (mobius K (u+Q*(W0+Z^p))*mobius K (v+B*(W0+Z^p))) := by
    split_ifs <;> ring
  rw [he,hgate,hfirst,hsecond,hprod]
  ring

theorem fiber_pair_scalar_abs (Q B u v D1 D2 : Polynomial K) (n1 n2 : ℕ)
    (S : Finset (Polynomial K)) :
    |fiberFamilyScalar K Q u D1 n1 S*fiberFamilyScalar K B v D2 n2 S| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_mul (fiberFamilyScalar_abs K Q u D1 n1 S)
    (fiberFamilyScalar_abs K B v D2 n2 S) (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)).trans (by norm_num)

/-- With D2=1 the second character has exponent zero everywhere. -/
theorem fiberShiftAt_one (P A u W0 Z : Polynomial K)
    (p : ℕ) [CharP K p] (hp : p.Prime) :
    fiberShiftAt K P 1 A u W0 Z p hp = 1 := by
  classical
  unfold fiberShiftAt
  split_ifs with hP
  · simp only [localExponent]
    split_ifs <;> simp [factorMultiplicity,normalizedFactors_one]
  · rfl

/-- The lower branch retains the constant Mobius weight of Q,
including the case where that weight is zero. -/
theorem fiber_single_pointwise
    (pellet : PelletIdentity K (normResultant K))
    (p : ℕ) [CharP K p] (hp : p.Prime) (hodd : p ≠ 2)
    (Q B u v h W0 Z D : Polynomial K) (n : ℕ)
    (S : Finset (Polynomial K))
    (hh : h ≠ 0) (hQh : IsCoprime Q h)
    (hQ : Q.Monic) (hQu : IsCoprime Q u)
    (h1 : (u+Q*(W0+Z^p)).Monic)
    (hn : 0 < (u+Q*(W0+Z^p)).natDegree)
    (hd : (u+Q*(W0+Z^p)).natDegree=n)
    (hD : Q*(u+Q*(W0+Z^p)).derivative-Q.derivative*(u+Q*(W0+Z^p))=D)
    (hD0 : D ≠ 0) (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    (hs : primeDivisors K D ⊆ S) (hsh : primeDivisors K h ⊆ S) :
    (if IsCoprime (u+Q*(W0+Z^p)) h then
      mobius K (u+Q*(W0+Z^p))*mobius K Q else 0) =
      (fiberFamilyScalar K Q u D n S*mobius K Q) *
        ∏ P ∈ S, fiberLocalAt K P Q B u v h W0 D 1 Z p hp := by
  classical
  have hgate := fiberGate_product K h (u+Q*(W0+Z^p)) hh S hS hsh
  have hfirst := fiber_mobius_shifted_product K pellet p hp hodd
    Q u W0 Z D n S hQ hQu h1 hn hd hD hD0 hS hs
  have hprod : (∏ P ∈ S, fiberLocalAt K P Q B u v h W0 D 1 Z p hp) =
      (∏ P ∈ S, fiberGate K P h (u+Q*(W0+Z^p))) *
        ∏ P ∈ S,(fiberShiftAt K P D Q u W0 Z p hp : ℝ) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro P hP
    rw [fiberLocalAt_factor K P Q B u v h W0 D 1 Z p hp (hS P hP) hQh,
      fiberShiftAt_one K P B v W0 Z p hp,Int.cast_one,mul_one]
  have he : (if IsCoprime (u+Q*(W0+Z^p)) h then
      mobius K (u+Q*(W0+Z^p))*mobius K Q else 0) =
      (if IsCoprime (u+Q*(W0+Z^p)) h then (1:ℝ) else 0) *
        (mobius K (u+Q*(W0+Z^p))*mobius K Q) := by
    split_ifs <;> ring
  rw [he,hgate,hfirst,hprod]
  ring

end Local

#print axioms fiber_residue_map
#print axioms derivative_kernel_powers
#print axioms derivative_fiber_powers
#print axioms derivative_fiber_power_sum
#print axioms coprime_iff_no_prime
#print axioms fiberGate_product
#print axioms fiberScalarAt_abs
#print axioms fiber_norm_character_at
#print axioms fiberFamilyScalar_abs
#print axioms fiber_mobius_shifted_product
#print axioms fiber_gate_at_residue
#print axioms fiberLocalAt_factor
#print axioms fiber_pair_pointwise
#print axioms fiber_pair_scalar_abs
#print axioms fiberShiftAt_one
#print axioms fiber_single_pointwise
end
end TwinGoldFqt
