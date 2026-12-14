import TwinGoldFqt.ResultantNormalization
import TwinGoldFqt.PelletResultant
import TwinGoldFqt.TotientCRT

/-! Construct a base-field resultant candidate by norms, and prove
the finite-field norm character transport. Reciprocity and comparison
with a splitting-field root product still require an independent proof.
-/
namespace TwinGoldFqt
noncomputable section
attribute [local instance] Classical.propDecidable
variable (K : Type*) [Field K] [Fintype K]

def residueNorm (P g : Polynomial K) : K :=
  Algebra.norm K (AdjoinRoot.mk P g)

theorem residueNorm_mul (P g h : Polynomial K) :
    residueNorm K P (g*h) = residueNorm K P g*residueNorm K P h := by
  unfold residueNorm
  rw [map_mul,map_mul]

theorem residueNorm_congr (P g h : Polynomial K) (hd : P ∣ g-h) :
    residueNorm K P g = residueNorm K P h := by
  unfold residueNorm
  rw [AdjoinRoot.mk_eq_mk.mpr hd]

theorem residueNorm_eq_zero_iff (P g : Polynomial K)
    (hm : P.Monic) (hi : Irreducible P) :
    residueNorm K P g = 0 ↔ P ∣ g := by
  letI : Fact (Irreducible P) := ⟨hi⟩
  unfold residueNorm
  rw [Algebra.norm_eq_zero_iff_of_basis (AdjoinRoot.powerBasisAux' hm),
    AdjoinRoot.mk_eq_zero]

/-- The leading coefficient and multiplicities are retained for
nonmonic first arguments. This defines a concrete K-valued function. -/
def normResultant (f g : Polynomial K) : K :=
  f.leadingCoeff^g.natDegree *
    ∏ P ∈ primeDivisors K f, (residueNorm K P g)^factorMultiplicity K f P

theorem normResultant_monic_mul (f g h : Polynomial K) (hf : f.Monic) :
    normResultant K f (g*h) = normResultant K f g*normResultant K f h := by
  classical
  unfold normResultant
  simp only [hf.leadingCoeff,one_pow,one_mul,residueNorm_mul,mul_pow,Finset.prod_mul_distrib]

theorem normResultant_monic_reduce (f g h : Polynomial K) (hf : f.Monic) :
    normResultant K f (g+f*h) = normResultant K f g := by
  classical
  unfold normResultant
  simp only [hf.leadingCoeff,one_pow,one_mul]
  apply Finset.prod_congr rfl
  intro P hp
  have hd := (primeDivisor_properties K f P hp).2.2
  have he : P ∣ (g+f*h)-g := by
    convert dvd_mul_of_dvd_left hd h using 1 <;> ring
  rw [residueNorm_congr K P _ _ he]

theorem normResultant_monic_nonzero (f g : Polynomial K) (hf : f.Monic)
    (hc : IsCoprime f g) : normResultant K f g ≠ 0 := by
  classical
  unfold normResultant
  simp only [hf.leadingCoeff,one_pow,one_mul]
  apply Finset.prod_ne_zero_iff.mpr
  intro P hp
  obtain ⟨hm,hi,hd⟩ := primeDivisor_properties K f P hp
  have hne : residueNorm K P g ≠ 0 := by
    intro hz
    exact hi.not_isUnit (hc.isUnit_of_dvd' hd ((residueNorm_eq_zero_iff K P g hm hi).mp hz))
  exact pow_ne_zero _ hne

theorem normResultant_zero_of_common_prime (f g P : Polynomial K)
    (hf : f ≠ 0) (hm : P.Monic) (hi : Irreducible P) (hd : P ∣ f) (hg : P ∣ g) :
    normResultant K f g = 0 := by
  classical
  unfold normResultant
  have hP := (primeDivisor_mem_iff K P f hf hm hi).mpr hd
  have he : 0 < factorMultiplicity K f P :=
    (multiplicity_positive_iff K f P hf hm hi).mpr hd
  rw [Finset.prod_eq_zero hP (by rw [(residueNorm_eq_zero_iff K P g hm hi).mpr hg,zero_pow he.ne']),mul_zero]

/-- Repeated factors give a zero derivative resultant in the actual
norm-product definition. This is the degenerate Pellet branch. -/
theorem normResultant_repeated_factor (f : Polynomial K) (hf : f.Monic)
    (hn : ¬ Squarefree f) : normResultant K f f.derivative = 0 := by
  classical
  have hns : ¬ f.Separable := fun hs => hn (PerfectField.separable_iff_squarefree.mp hs)
  have hnc : ¬ IsCoprime f f.derivative := hns
  have hD : ∃ P ∈ primeDivisors K f, P ∣ f.derivative := by
    by_contra! hnot
    apply hnc
    have hcop : IsCoprime (∏ P ∈ factorSupport K f,P^factorMultiplicity K f P) f.derivative := by
      apply IsCoprime.prod_left
      intro P hp
      have hP := factorSupport_monic_prime K f P hp
      have hm : P ∈ primeDivisors K f := by
        rw [← factorSupport_eq_primeDivisors K f hf.ne_zero]
        exact hp
      exact ((hP.2.irreducible.isCoprime_or_dvd f.derivative).resolve_right (hnot P hm)).pow_left
    have he := factor_product K f
    rw [hf.leadingCoeff,map_one,one_mul] at he
    rw [he] at hcop
    exact hcop
  obtain ⟨P,hP,hd⟩ := hD
  obtain ⟨hm,hi,hdiv⟩ := primeDivisor_properties K f P hP
  exact normResultant_zero_of_common_prime K f f.derivative P hf.ne_zero hm hi hdiv hd

/-- It suffices to prove reciprocity for this norm-product function
to discharge all of ClassicalResultantLaws. -/
theorem normResultant_laws_of_reciprocity
    (H : ∀ f g : Polynomial K, f ≠ 0 → g ≠ 0 →
      normResultant K f g = (-1 : K)^(f.natDegree*g.natDegree)*normResultant K g f) :
    ClassicalResultantLaws K (normResultant K) :=
  ⟨normResultant_monic_mul K,normResultant_monic_reduce K,H,normResultant_monic_nonzero K⟩

section Character
variable (L : Type*) [Field L] [Fintype L] [DecidableEq L]

theorem smallInt_cast_inj (hodd : ringChar L ≠ 2) (a b : ℤ)
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) (he : (a : L) = (b : L)) :
    a=b := by
  obtain ⟨hal,hau⟩ := abs_le.mp ha
  obtain ⟨hbl,hbu⟩ := abs_le.mp hb
  have hne := Ring.neg_one_ne_one_of_char_ne_two hodd
  have ha0 : a = -1 ∨ a = 0 ∨ a = 1 := by omega
  have hb0 : b = -1 ∨ b = 0 ∨ b = 1 := by omega
  rcases ha0 with rfl | rfl | rfl <;> rcases hb0 with rfl | rfl | rfl <;>
    first | rfl | (norm_num at he <;> tauto)

end Character

/-- The exponent identity underlying norm-character transport. -/
theorem norm_character_exponent (q Q : ℕ)
    (hq : 1 < q) (hqodd : q%2=1) (hQodd : Q%2=1) (hd : q-1 ∣ Q-1) :
    ((Q-1)/(q-1))*(q/2) = Q/2 := by
  have he := Nat.div_mul_cancel hd
  have hq' : q-1=2*(q/2) := by omega
  have hQ' : Q-1=2*(Q/2) := by omega
  have h2 : 2 * (((Q-1)/(q-1))*(q/2)) = 2*(Q/2) := by
    calc
      _ = ((Q-1)/(q-1)) * (2*(q/2)) := by ring
      _ = ((Q-1)/(q-1)) * (q-1) := congrArg (fun z : ℕ => ((Q-1)/(q-1))*z) hq'.symm
      _ = Q-1 := he
      _ = _ := hQ'
  omega

section NormCharacter
variable (L : Type*) [Field L] [Fintype L] [DecidableEq L] [Algebra K L]
variable [DecidableEq K]

theorem quadraticChar_norm_transport (hodd : ringChar K ≠ 2)
    (hoddL : ringChar L ≠ 2)
    (hd : Fintype.card K-1 ∣ Fintype.card L-1) (x : L) :
    quadraticChar K (Algebra.norm K x) = quadraticChar L x := by
  have hq := FiniteField.odd_card_of_char_ne_two hodd
  have hQ := FiniteField.odd_card_of_char_ne_two hoddL
  have he := norm_character_exponent (Fintype.card K) (Fintype.card L)
    Fintype.one_lt_card hq hQ hd
  apply smallInt_cast_inj L hoddL _ _ (quadratic_abs_le_one K _) (quadratic_abs_le_one L _)
  have hnorm := FiniteField.algebraMap_norm_eq_pow (K := K) (K' := L) (x := x)
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at hnorm
  have h : algebraMap K L (quadraticChar K (Algebra.norm K x) : K) =
      (quadraticChar L x : L) := by
    rw [quadraticChar_eq_pow_of_char_ne_two' hodd, map_pow,hnorm,← pow_mul,he,
      quadraticChar_eq_pow_of_char_ne_two' hoddL]
  simpa only [map_intCast] using h

end NormCharacter

#print axioms residueNorm_mul
#print axioms residueNorm_congr
#print axioms residueNorm_eq_zero_iff
#print axioms normResultant_monic_mul
#print axioms normResultant_monic_reduce
#print axioms normResultant_monic_nonzero
#print axioms normResultant_zero_of_common_prime
#print axioms normResultant_repeated_factor
#print axioms normResultant_laws_of_reciprocity
#print axioms smallInt_cast_inj
#print axioms norm_character_exponent
#print axioms quadraticChar_norm_transport

end
end TwinGoldFqt
