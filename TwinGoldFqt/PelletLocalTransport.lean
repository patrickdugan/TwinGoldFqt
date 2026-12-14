import TwinGoldFqt.NormRootProduct

/-! The pointwise character transport from the actual norm-resultant
to residue-field characters. This is the arithmetic link between
Pellet and the local trace factors, independent of cohomology. -/
namespace TwinGoldFqt
noncomputable section
attribute [local instance] Classical.propDecidable
variable (K : Type*) [Field K] [Fintype K] [DecidableEq K]

local instance pelletResidueFintype (P : Polynomial K) [Fact P.Monic] :
    Fintype (AdjoinRoot P) := quotientFintype K P Fact.out

local instance pelletResidueDecidableEq (P : Polynomial K) :
    DecidableEq (AdjoinRoot P) := Classical.decEq _

/-- The residue-field quadratic character equals the base-field
character of its norm, with all field-size and characteristic
hypotheses instantiated by the concrete quotient. -/
theorem residue_norm_character (P g : Polynomial K)
    [Fact P.Monic] [Fact (Irreducible P)]
    (p : ℕ) [CharP K p] (hp : p.Prime) (hodd : p ≠ 2) :
    quadraticChar K (residueNorm K P g) =
      quadraticChar (AdjoinRoot P) (AdjoinRoot.mk P g) := by
  have hK : ringChar K = p :=
    CharP.ringChar_of_prime_eq_zero hp (CharP.cast_eq_zero K p)
  have hP := residue_ringChar K P p hp
  have hd : Fintype.card K-1 ∣ Fintype.card (AdjoinRoot P)-1 := by
    erw [residue_card K P]
    simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow (Fintype.card K) 1 P.natDegree
  exact quadraticChar_norm_transport K (AdjoinRoot P)
    (by rwa [hK]) (by rwa [hP]) hd (AdjoinRoot.mk P g)

/-- Total notation for the local character on a monic irreducible
factor, with harmless default outside that index set. -/
def normLocalCharacter (P g : Polynomial K) : ℤ := by
  classical
  exact if h : P.Monic ∧ Irreducible P then
    letI : Fact P.Monic := ⟨h.1⟩
    letI : Fact (Irreducible P) := ⟨h.2⟩
    quadraticChar (AdjoinRoot P) (AdjoinRoot.mk P g)
  else 1

theorem normLocalCharacter_eq (P g : Polynomial K)
    (hm : P.Monic) (hi : Irreducible P)
    (p : ℕ) [CharP K p] (hp : p.Prime) (hodd : p ≠ 2) :
    normLocalCharacter K P g = quadraticChar K (residueNorm K P g) := by
  classical
  unfold normLocalCharacter
  rw [dif_pos (show P.Monic ∧ Irreducible P from ⟨hm,hi⟩)]
  letI : Fact P.Monic := ⟨hm⟩
  letI : Fact (Irreducible P) := ⟨hi⟩
  exact (residue_norm_character K P g p hp hodd).symm

/-- All multiplicities are retained, including even exponents and
common roots. The leading coefficient of D contributes its own
constant character to the full expression. -/
theorem normResultant_character_product (D g : Polynomial K)
    (p : ℕ) [CharP K p] (hp : p.Prime) (hodd : p ≠ 2) :
    quadraticChar K (normResultant K D g) =
      (quadraticChar K D.leadingCoeff)^g.natDegree *
        ∏ P ∈ primeDivisors K D,
          (normLocalCharacter K P g)^factorMultiplicity K D P := by
  classical
  unfold normResultant
  rw [map_mul,map_pow,map_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro P hP
  have h := primeDivisor_properties K D P hP
  rw [map_pow,normLocalCharacter_eq K P g h.1 h.2.1 p hp hodd]

/-- Pointwise character factorization for the actual affine
polynomial. The only remaining input here is Pellet's identity;
resultant reciprocity has already been constructed. -/
theorem family_mobius_norm_local
    (pellet : PelletIdentity K (normResultant K))
    (p : ℕ) [CharP K p] (hp : p.Prime) (hodd : p ≠ 2)
    (Q u W f D : Polynomial K) (n : ℕ)
    (hQ : Q.Monic) (hc : IsCoprime Q u) (hfm : f.Monic)
    (hn : 0 < f.natDegree) (hdeg : f.natDegree = n)
    (hf : f = u+Q*W)
    (hD : Q*f.derivative-Q.derivative*f = D) (hD0 : D ≠ 0) :
    mobius K f =
      ((-1 : ℝ)^n * (quadraticChar K
        ((-1 : K)^(n*(n-1)/2)*familyResultantScalar K (normResultant K) Q u D n) : ℝ)) *
      ((quadraticChar K D.leadingCoeff : ℝ)^n *
        ∏ P ∈ primeDivisors K D,
          (normLocalCharacter K P f : ℝ)^factorMultiplicity K D P) := by
  have hK : ringChar K = p :=
    CharP.ringChar_of_prime_eq_zero hp (CharP.cast_eq_zero K p)
  rw [family_mobius_resultant K (normResultant K)
    (normResultant_laws_proved K) pellet (by rwa [hK])
    Q u W f D n hQ hc hfm hn hdeg hf hD hD0,
    normResultant_character_product K D f p hp hodd,hdeg,
    Int.cast_mul,Int.cast_pow,Int.cast_prod]
  simp only [Int.cast_pow]

/-- The constant character extracted from each affine factor;
when the affine coefficient vanishes mod P the intercept supplies
the constant, rather than introducing a spurious root. -/
def localAffineScalar (P A u : Polynomial K)
    [Fact P.Monic] [Fact (Irreducible P)] : ℤ :=
  if P ∣ A then quadraticChar (AdjoinRoot P) (AdjoinRoot.mk P u)
  else quadraticChar (AdjoinRoot P) (AdjoinRoot.mk P A)

theorem localAffineScalar_abs (P A u : Polynomial K)
    [Fact P.Monic] [Fact (Irreducible P)] :
    |localAffineScalar K P A u| ≤ 1 := by
  unfold localAffineScalar
  split_ifs <;> exact quadratic_abs_le_one _ _

/-- Normalize each factor on a derivative fiber. The chosen
representative r is a polynomial with the prescribed derivative;
the variable Z enters through Z^p. The exponent zero convention
matches the actual localExponent, even at a character zero. -/
theorem local_affine_character_normalized
    (P D A u r Z : Polynomial K) [Fact P.Monic] [Fact (Irreducible P)]
    (p : ℕ) [CharP K p] (hp : p.Prime) (hodd : p%2=1) :
    (quadraticChar (AdjoinRoot P) (AdjoinRoot.mk P (u+A*(r+Z^p))))^
        factorMultiplicity K D P =
      (localAffineScalar K P A u)^factorMultiplicity K D P *
        (quadraticChar (AdjoinRoot P)
          (AdjoinRoot.mk P Z-residueShiftRoot K P A u r p hp))^
            localExponent K D A P := by
  classical
  by_cases hA : P ∣ A
  · have hz : AdjoinRoot.mk P A = 0 := AdjoinRoot.mk_eq_zero.mpr hA
    simp only [localAffineScalar,localExponent,if_pos hA,map_add,map_mul,map_pow,
      hz,zero_mul,add_zero,pow_zero,mul_one]
  · simp only [localAffineScalar,localExponent,if_neg hA,map_add,map_mul,map_pow]
    exact residue_affine_character_power K P A u r p hp hodd hA
      (AdjoinRoot.mk P Z) (factorMultiplicity K D P)

#print axioms residue_norm_character
#print axioms normLocalCharacter_eq
#print axioms normResultant_character_product
#print axioms family_mobius_norm_local
#print axioms localAffineScalar_abs
#print axioms local_affine_character_normalized
end
end TwinGoldFqt
