import TwinGoldFqt.CompleteProduct

/-!
Arithmetic bridge for the Wronskian character on a derivative fiber.
The resultant convention is Res(f,g)=lc(f)^deg(g) ∏_{f(α)=0} g(α),
with roots counted with multiplicity. The root-list calculations are in PelletResultant. Descent from a
splitting field to a polynomial resultant over K is still a named
classical input, as is the remaining cycle-count step of Pellet's identity.

References: Gelfand–Kapranov–Zelevinsky, Discriminants, Resultants and
Multidimensional Determinants, Ch. 12 §1, product formula (1.3);
Carmon–Rudnick, Q. J. Math., doi:10.1093/qmath/has047, (1.5);
Bhargava–Ivanyos–Mittal–Saxena, ECCC TR17-016, Definition 2.5 and
Lemma 3.3 (resultant as norm for a monic irreducible polynomial).
-/
namespace TwinGoldFqt

noncomputable section

variable (K : Type*) [Field K] [Fintype K]

/-- Separately stated classical laws for the polynomial resultant.
The reduction law requires a monic first polynomial: for a nonmonic
first polynomial there is a degree-dependent leading-coefficient factor.
The zero second polynomial is permitted in the monic laws, with the
empty product convention when the first polynomial is 1. -/
structure ClassicalResultantLaws (R : Polynomial K → Polynomial K → K) : Prop where
  monic_mul : ∀ f g h, f.Monic → R f (g*h) = R f g * R f h
  monic_reduce : ∀ f g h, f.Monic → R f (g+f*h) = R f g
  swap : ∀ f g, f ≠ 0 → g ≠ 0 →
    R f g = (-1 : K)^(f.natDegree*g.natDegree) * R g f
  nonzero : ∀ f g, f.Monic → IsCoprime f g → R f g ≠ 0

/-- The denominator is fixed on a family u+QW of fixed degree.
Coprimality of Q,u is enough to prove that the denominator is nonzero. -/
theorem family_resultant_denominator (R : Polynomial K → Polynomial K → K)
    (laws : ClassicalResultantLaws K R) (Q u : Polynomial K) (n : ℕ)
    (hQ : Q.Monic) (hc : IsCoprime Q u) :
    (-1 : K)^(n*Q.natDegree) * R Q u ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (laws.nonzero Q u hQ hc)

def familyResultantScalar (R : Polynomial K → Polynomial K → K)
    (Q u D : Polynomial K) (n : ℕ) : K :=
  (-1 : K)^(n*D.natDegree) / ((-1 : K)^(n*Q.natDegree)*R Q u)

/-- The exact Wronskian resultant identity, with both normalization
signs present. D may be constant but is nonzero. No condition on
the degree of f' is needed (including characteristic degree drops). -/
theorem family_resultant_identity (R : Polynomial K → Polynomial K → K)
    (laws : ClassicalResultantLaws K R) (Q u W f D : Polynomial K) (n : ℕ)
    (hQ : Q.Monic) (hc : IsCoprime Q u) (hfm : f.Monic)
    (hdeg : f.natDegree = n) (hf : f = u+Q*W)
    (hD : Q*f.derivative-Q.derivative*f = D) (hD0 : D ≠ 0) :
    R f f.derivative = familyResultantScalar K R Q u D n * R D f := by
  have hden : R f Q = (-1 : K)^(n*Q.natDegree)*R Q u := by
    rw [laws.swap f Q hfm.ne_zero hQ.ne_zero,hdeg,hf,laws.monic_reduce Q u W hQ]
  have hnum : R f D = R f Q * R f f.derivative := by
    have he : D = Q*f.derivative+f*(-Q.derivative) := by rw [← hD]; ring
    rw [he,laws.monic_reduce f _ _ hfm,laws.monic_mul f _ _ hfm]
  have hm : ((-1 : K)^(n*Q.natDegree)*R Q u)*R f f.derivative =
      (-1 : K)^(n*D.natDegree)*R D f := by
    rw [← hden,← hnum,laws.swap f D hfm.ne_zero hD0,hdeg]
  have hne := family_resultant_denominator K R laws Q u n hQ hc
  unfold familyResultantScalar
  calc
    _ = ((-1 : K)^(n*D.natDegree)*R D f) /
        ((-1 : K)^(n*Q.natDegree)*R Q u) :=
      (eq_div_iff hne).mpr (by simpa only [mul_comm] using hm)
    _ = _ := by simp only [div_eq_mul_inv]; ring

section Characters

variable [DecidableEq K]

/-- Pellet plus the monic discriminant/resultant normalization.
This is a classical theorem to be instantiated, not a Lean axiom.
The positive-degree condition avoids defining the discriminant of 1. -/
def PelletIdentity (R : Polynomial K → Polynomial K → K) : Prop :=
  ringChar K ≠ 2 → ∀ f : Polynomial K, f.Monic → 0 < f.natDegree →
    mobius K f = (-1 : ℝ)^f.natDegree *
      (quadraticChar K ((-1 : K)^(f.natDegree*(f.natDegree-1)/2) * R f f.derivative) : ℝ)

/-- Reduction to one resultant character with a fixed scalar. This
is a pointwise identity, not a character-sum or analytic hypothesis. -/
theorem family_mobius_resultant (R : Polynomial K → Polynomial K → K)
    (laws : ClassicalResultantLaws K R) (pellet : PelletIdentity K R)
    (hodd : ringChar K ≠ 2) (Q u W f D : Polynomial K) (n : ℕ)
    (hQ : Q.Monic) (hc : IsCoprime Q u) (hfm : f.Monic)
    (hn : 0 < f.natDegree) (hdeg : f.natDegree = n) (hf : f = u+Q*W)
    (hD : Q*f.derivative-Q.derivative*f = D) (hD0 : D ≠ 0) :
    mobius K f =
      ((-1 : ℝ)^n * (quadraticChar K
        ((-1 : K)^(n*(n-1)/2)*familyResultantScalar K R Q u D n) : ℝ)) *
      (quadraticChar K (R D f) : ℝ) := by
  rw [pellet hodd f hfm hn,hdeg,
    family_resultant_identity K R laws Q u W f D n hQ hc hfm hdeg hf hD hD0]
  rw [← mul_assoc,map_mul,Int.cast_mul]
  ring

end Characters

section LocalNormalization

variable (L : Type*) [Field L] [Fintype L] [DecidableEq L]

/-- An odd power preserves the quadratic character, even at zero. -/
theorem quadratic_odd_power (x : L) (p : ℕ) (hp : p % 2 = 1) :
    quadraticChar L (x^p) = quadraticChar L x := by
  rw [map_pow,character_positive_power L x p (by omega),hp]
  by_cases hx : x = 0
  · simp [hx,quadraticChar_zero]
  · simp [hx]

end LocalNormalization

local instance normalizationResidueFintype (P : Polynomial K) [Fact P.Monic] :
    Fintype (AdjoinRoot P) := quotientFintype K P Fact.out

local instance normalizationResidueDecidableEq (P : Polynomial K) :
    DecidableEq (AdjoinRoot P) := Classical.decEq _

/-- The actual affine residue character equals the character of the
coefficient times the character of the shifted variable. There is no
extra sign, even at the root. -/
theorem residue_affine_character (P A u r : Polynomial K)
    [Fact P.Monic] [Fact (Irreducible P)]
    (p : ℕ) [CharP K p] (hp : p.Prime) (hodd : p % 2 = 1)
    (hA : ¬ P ∣ A) (s : AdjoinRoot P) :
    quadraticChar (AdjoinRoot P)
      (AdjoinRoot.mk P u + AdjoinRoot.mk P A * (AdjoinRoot.mk P r + s^p)) =
      quadraticChar (AdjoinRoot P) (AdjoinRoot.mk P A) *
        quadraticChar (AdjoinRoot P) (s-residueShiftRoot K P A u r p hp) := by
  have ha : AdjoinRoot.mk P A ≠ 0 := fun hz => hA (AdjoinRoot.mk_eq_zero.mp hz)
  have he : AdjoinRoot.mk P u + AdjoinRoot.mk P A * (AdjoinRoot.mk P r + s^p) =
      AdjoinRoot.mk P A * (s-residueShiftRoot K P A u r p hp)^p := by
    rw [residueShiftRoot_power K P A u r p hp]
    field_simp
    <;> ring
  rw [he,map_mul,quadratic_odd_power (AdjoinRoot P) _ p hodd]

/-- Local factor normalization with the exact multiplicity exponent,
including even positive and zero multiplicity. -/
theorem residue_affine_character_power (P A u r : Polynomial K)
    [Fact P.Monic] [Fact (Irreducible P)]
    (p : ℕ) [CharP K p] (hp : p.Prime) (hodd : p % 2 = 1)
    (hA : ¬ P ∣ A) (s : AdjoinRoot P) (e : ℕ) :
    quadraticChar (AdjoinRoot P)
      (AdjoinRoot.mk P u + AdjoinRoot.mk P A * (AdjoinRoot.mk P r + s^p)) ^ e =
      quadraticChar (AdjoinRoot P) (AdjoinRoot.mk P A) ^ e *
        quadraticChar (AdjoinRoot P) (s-residueShiftRoot K P A u r p hp) ^ e := by
  rw [residue_affine_character K P A u r p hp hodd hA s,mul_pow]

#print axioms family_resultant_denominator
#print axioms family_resultant_identity
#print axioms family_mobius_resultant
#print axioms quadratic_odd_power
#print axioms residue_affine_character
#print axioms residue_affine_character_power

end
end TwinGoldFqt
