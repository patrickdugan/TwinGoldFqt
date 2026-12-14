import TwinGoldFqt.NormResultant
import Mathlib.GroupTheory.Perm.Cycle.Type

/-! Actual Frobenius cycles of polynomial roots and their sign.
This works with the pinned pre-Sylvester Mathlib. The remaining
discriminant step is isolated as an explicit root-product equality. -/
namespace TwinGoldFqt
noncomputable section
open Equiv Equiv.Perm Polynomial

section Permutations
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Count fixed roots as cycles of length one, as well as every
nontrivial cycle factor. -/
theorem pellet_orbit_card (σ : Perm α) :
    Nat.card (Quotient (SameCycle.setoid σ)) =
      σ.cycleFactorsFinset.card + Fintype.card (Function.fixedPoints σ) := by
  classical
  let C := ↥σ.cycleFactorsFinset
  let X := Function.fixedPoints σ
  have hex (c : C) : ∃ x, x ∈ (c.val).support :=
    (mem_cycleFactorsFinset_iff.mp c.property).1.nonempty_support
  choose r hr using hex
  have hmove (c : C) : σ (r c) ≠ r c :=
    mem_support.mp (mem_cycleFactorsFinset_support_le c.property (hr c))
  have hcycle (c : C) : σ.cycleOf (r c) = c.val :=
    (cycle_is_cycleOf (hr c) c.property).symm
  let F : C ⊕ X → Quotient (SameCycle.setoid σ) :=
    fun z => match z with
      | Sum.inl c => Quotient.mk _ (r c)
      | Sum.inr x => Quotient.mk _ x.val
  have hi : Function.Injective F := by
    rintro (c | x) (d | y) h
    · have hcd : σ.SameCycle (r c) (r d) := Quotient.exact h
      have he := hcd.cycleOf_eq
      rw [hcycle,hcycle] at he
      exact congrArg Sum.inl (Subtype.ext he)
    · have hcy : σ.SameCycle (r c) y.val := Quotient.exact h
      have he := hcy.eq_of_right y.property
      exact False.elim (hmove c (by rw [he]; exact y.property))
    · have hxd : σ.SameCycle x.val (r d) := Quotient.exact h
      have he := hxd.symm.eq_of_right x.property
      exact False.elim (hmove d (by rw [he]; exact x.property))
    · have hxy : σ.SameCycle x.val y.val := Quotient.exact h
      exact congrArg Sum.inr (Subtype.ext (hxy.eq_of_left x.property))
  have hs : Function.Surjective F := by
    intro q
    refine Quotient.inductionOn q (fun x => ?_)
    by_cases hx : σ x = x
    · exact ⟨Sum.inr ⟨x,hx⟩,rfl⟩
    · let c : C := ⟨σ.cycleOf x,cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_support.mpr hx)⟩
      refine ⟨Sum.inl c,Quotient.sound ?_⟩
      have hm : r c ∈ (σ.cycleOf x).support := hr c
      exact ((mem_support_cycleOf_iff' hx).mp hm).symm
  calc
    _ = Nat.card (C ⊕ X) := (Nat.card_congr (Equiv.ofBijective F ⟨hi,hs⟩)).symm
    _ = _ := by simp [Nat.card_eq_fintype_card,C,X]

/-- The sign identity with no subtraction in the exponent. -/
theorem pellet_sign_orbit (σ : Perm α) :
    (sign σ : ℤ) * (-1 : ℤ)^Nat.card (Quotient (SameCycle.setoid σ)) =
      (-1 : ℤ)^Fintype.card α := by
  classical
  have hcard := pellet_orbit_card σ
  rw [card_fixedPoints] at hcard
  have hcount : σ.cycleFactorsFinset.card = σ.cycleType.card := by
    simp [cycleType_def]
  rw [hcount] at hcard
  have hle : σ.cycleType.sum ≤ Fintype.card α := by
    rw [sum_cycleType]
    exact Finset.card_le_univ _
  have he : σ.cycleType.sum + σ.cycleType.card +
      (σ.cycleType.card + (Fintype.card α - σ.cycleType.sum)) =
      Fintype.card α + 2*σ.cycleType.card := by omega
  have hu : sign σ * (-1 : ℤˣ)^Nat.card (Quotient (SameCycle.setoid σ)) =
      (-1 : ℤˣ)^Fintype.card α := by
    rw [sign_of_cycleType,hcard,← pow_add,he,pow_add,pow_mul]
    simp
  simpa using congrArg (fun u : ℤˣ => (u : ℤ)) hu

end Permutations

variable (K : Type*) [Field K] [Fintype K]
variable (L : Type*) [Field L] [Algebra K L]

/-- Restrict any base-field automorphism to the actual root set.
No global action on a chosen splitting-field embedding is needed. -/
def pelletRootAction (f : Polynomial K) : (L ≃ₐ[K] L) →* Perm (f.rootSet L) where
  toFun g := {
    toFun := fun x => ⟨g x.val,Polynomial.rootSet_mapsTo g.toAlgHom x.property⟩
    invFun := fun x => ⟨g.symm x.val,Polynomial.rootSet_mapsTo g.symm.toAlgHom x.property⟩
    left_inv := fun x => Subtype.ext (g.symm_apply_apply x.val)
    right_inv := fun x => Subtype.ext (g.apply_symm_apply x.val) }
  map_one' := by
    apply Equiv.ext
    intro x
    apply Subtype.ext
    rfl
  map_mul' g h := by
    apply Equiv.ext
    intro x
    apply Subtype.ext
    rfl

section FiniteExtension
variable [Finite L] [Normal K L]

def pelletFrobeniusPerm (f : Polynomial K) : Perm (f.rootSet L) :=
  pelletRootAction K L f (FiniteField.frobeniusAlgEquivOfAlgebraic K L)

theorem pellet_frob_perm_apply (f : Polynomial K) (x : f.rootSet L) :
    (pelletFrobeniusPerm K L f x).val = x.val^Fintype.card K := by
  change FiniteField.frobeniusAlgEquivOfAlgebraic K L x.val = _
  rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic]

theorem pellet_frob_perm_pow (f : Polynomial K) (m : ℕ) (x : f.rootSet L) :
    (((pelletFrobeniusPerm K L f)^m) x).val =
      (FiniteField.frobeniusAlgEquivOfAlgebraic K L ^ m) x.val := by
  unfold pelletFrobeniusPerm
  rw [← map_pow] <;> rfl

/-- Frobenius orbits agree with the equality classes of minimal
polynomials, since Frobenius generates the finite-field Galois group. -/
theorem pellet_sameCycle_iff (f : Polynomial K) (x y : f.rootSet L) :
    (pelletFrobeniusPerm K L f).SameCycle x y ↔
      minpoly K x.val = minpoly K y.val := by
  constructor
  · intro h
    obtain ⟨m,hm⟩ := h.exists_nat_pow_eq
    have he : (FiniteField.frobeniusAlgEquivOfAlgebraic K L ^ m) x.val = y.val := by
      rw [← pellet_frob_perm_pow K L f m x,hm]
    have hmin := minpoly.algEquiv_eq (FiniteField.frobeniusAlgEquivOfAlgebraic K L ^ m) x.val
    rw [he] at hmin
    exact hmin.symm
  · intro h
    obtain ⟨g,hg⟩ := (Normal.minpoly_eq_iff_mem_orbit L).mp h.symm
    obtain ⟨m,hm⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow K L).2 g
    have he : ((pelletFrobeniusPerm K L f)^m.val) x = y := by
      apply Subtype.ext
      rw [pellet_frob_perm_pow K L f m.val x]
      change (FiniteField.frobeniusAlgEquivOfAlgebraic K L ^ m.val) = g at hm
      exact (congrArg (fun a : L ≃ₐ[K] L => a x.val) hm).trans hg
    exact ⟨(m.val : ℤ),by simpa only [zpow_natCast] using he⟩

theorem pellet_root_minpoly_mem (f : Polynomial K) (hf : f ≠ 0)
    (x : f.rootSet L) : minpoly K x.val ∈ primeDivisors K f := by
  have hr := Polynomial.aeval_eq_zero_of_mem_rootSet x.property
  have hint' : IsIntegral K x.val := Algebra.IsIntegral.isIntegral x.val
  exact (primeDivisor_mem_iff K (minpoly K x.val) f hf (minpoly.monic hint')
    (minpoly.irreducible hint')).mpr (minpoly.dvd K x.val hr)

/-- Every actual prime divisor has a representative root in the
splitting field, with minimal polynomial precisely that monic factor. -/
theorem pellet_exists_root_minpoly (f : Polynomial K) (hf : f ≠ 0)
    (hs : (f.map (algebraMap K L)).Splits) (P : ↥(primeDivisors K f)) :
    ∃ x : f.rootSet L, minpoly K x.val = P.val := by
  classical
  obtain ⟨hm,hi,hd⟩ := primeDivisor_properties K f P.val P.property
  have hsp := hs.of_dvd (Polynomial.map_ne_zero hf) (Polynomial.map_dvd (algebraMap K L) hd)
  have hne := hsp.roots_ne_zero (by rw [Polynomial.natDegree_map]; exact hi.natDegree_pos.ne')
  obtain ⟨z,hz⟩ := Multiset.exists_mem_of_ne_zero hne
  have hzP : aeval z P.val = 0 := (Polynomial.mem_aroots.mp hz).2
  refine ⟨⟨z,Polynomial.mem_rootSet.mpr ⟨hf,Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero hd hzP⟩⟩,?_⟩
  exact (minpoly.eq_of_irreducible_of_monic hi hzP hm).symm

def pelletCycleEquiv (f : Polynomial K) (hf : f ≠ 0)
    (hs : (f.map (algebraMap K L)).Splits) :
    Quotient (SameCycle.setoid (pelletFrobeniusPerm K L f)) ≃ ↥(primeDivisors K f) := by
  classical
  let F : Quotient (SameCycle.setoid (pelletFrobeniusPerm K L f)) → ↥(primeDivisors K f) :=
    Quotient.lift (fun x : f.rootSet L =>
      ⟨minpoly K x.val,pellet_root_minpoly_mem K L f hf x⟩)
      (fun x y h => Subtype.ext ((pellet_sameCycle_iff K L f x y).mp h))
  refine Equiv.ofBijective F ⟨?_,?_⟩
  · intro x y
    refine Quotient.inductionOn₂ x y (fun a b h => ?_)
    apply Quotient.sound
    apply (pellet_sameCycle_iff K L f a b).mpr
    exact congrArg (fun P : ↥(primeDivisors K f) => P.val) h
  · intro P
    obtain ⟨x,hx⟩ := pellet_exists_root_minpoly K L f hf hs P
    exact ⟨Quotient.mk _ x,Subtype.ext hx⟩

theorem pellet_frob_sign [DecidableEq L] (f : Polynomial K) (hf : f.Monic) (hsep : f.Separable)
    (hs : (f.map (algebraMap K L)).Splits) :
    (sign (pelletFrobeniusPerm K L f) : ℤ) * (-1 : ℤ)^(primeDivisors K f).card =
      (-1 : ℤ)^f.natDegree := by
  classical
  have hc := Nat.card_congr (pelletCycleEquiv K L f hf.ne_zero hs)
  rw [Nat.card_eq_fintype_card (α := ↥(primeDivisors K f)),Fintype.card_coe] at hc
  have hroots := Polynomial.card_rootSet_eq_natDegree hsep hs
  have he := pellet_sign_orbit (pelletFrobeniusPerm K L f)
  rw [hc,hroots] at he
  exact he

/-- The actual root enumeration and Frobenius sign give Pellet's
formula once the base-field element is identified with the squared
Vandermonde. This separates descent from the permutation argument. -/
theorem pellet_of_vandermonde_descent [DecidableEq K] (hodd : ringChar K ≠ 2)
    (f : Polynomial K) (hf : f.Monic) (hsep : f.Separable)
    (hs : (f.map (algebraMap K L)).Splits) (disc : K)
    (e : Fin f.natDegree ≃ f.rootSet L)
    (hd : algebraMap K L disc = (Matrix.vandermonde (fun i => (e i).val)).det^2) :
    mobius K f = (-1 : ℝ)^f.natDegree * (quadraticChar K disc : ℝ) := by
  classical
  let σ := pelletFrobeniusPerm K L f
  let τ : Perm (Fin f.natDegree) := e.trans (σ.trans e.symm)
  let r : Fin f.natDegree → L := fun i => (e i).val
  have hr : Function.Injective r := fun i j h => e.injective (Subtype.ext h)
  have ha : ∀ i, (FiniteField.frobeniusAlgHom K L).toRingHom (r i) = r (τ i) := by
    intro i
    change (r i)^Fintype.card K = (e (e.symm (σ (e i)))).val
    rw [e.apply_symm_apply]
    exact (pellet_frob_perm_apply K L f (e i)).symm
  have hsign : sign τ = sign σ := by
    apply Equiv.Perm.sign_eq_sign_of_equiv τ σ e
    intro i
    change e (e.symm (σ (e i))) = _
    exact e.apply_symm_apply _
  have hp := pellet_vandermonde_cast (algebraMap K L) f.natDegree r hr
    (FiniteField.frobeniusAlgHom K L).toRingHom (fun x => rfl) τ ha hodd disc hd
  rw [hsign] at hp
  have hcast : (quadraticChar K disc : K) = ((sign σ : ℤ) : K) := by
    apply (algebraMap K L).injective
    simpa only [map_intCast] using hp
  have hu : |(sign σ : ℤ)| ≤ 1 := by
    rcases Int.units_eq_one_or (sign σ) with h | h <;> simp [h]
  have hχ := smallInt_cast_inj K hodd _ _ (quadratic_abs_le_one K disc) hu hcast
  have he := pellet_frob_sign K L f hf hsep hs
  change (sign σ : ℤ)*(-1 : ℤ)^(primeDivisors K f).card = _ at he
  have hsignsq : (sign σ : ℤ)*(sign σ : ℤ) = 1 := by
    rcases Int.units_eq_one_or (sign σ) with h | h <;> simp [h]
  have hmul : (-1 : ℤ)^(primeDivisors K f).card =
      (-1 : ℤ)^f.natDegree * quadraticChar K disc := by
    rw [hχ]
    calc
      _ = ((sign σ : ℤ)*(sign σ : ℤ))*(-1 : ℤ)^(primeDivisors K f).card := by rw [hsignsq,one_mul]
      _ = ((sign σ : ℤ)*(-1 : ℤ)^(primeDivisors K f).card)*(sign σ : ℤ) := by ring
      _ = _ := by rw [he]
  unfold mobius
  rw [if_pos ⟨hf.ne_zero,hsep.squarefree⟩]
  exact_mod_cast hmul

end FiniteExtension

/-- The repeated-root branch of the actual norm-resultant Pellet
identity needs no splitting-field assumptions. -/
theorem pellet_norm_repeated [DecidableEq K] (f : Polynomial K) (hf : f.Monic)
    (hns : ¬ Squarefree f) :
    mobius K f = (-1 : ℝ)^f.natDegree *
      (quadraticChar K ((-1 : K)^(f.natDegree*(f.natDegree-1)/2) *
        normResultant K f f.derivative) : ℝ) := by
  unfold mobius
  rw [if_neg (fun h => hns h.2),normResultant_repeated_factor K f hf hns,mul_zero,
    quadraticChar_zero,Int.cast_zero,mul_zero]

#print axioms pellet_orbit_card
#print axioms pellet_sign_orbit
#print axioms pelletRootAction
#print axioms pellet_frob_perm_apply
#print axioms pellet_frob_perm_pow
#print axioms pellet_sameCycle_iff
#print axioms pellet_root_minpoly_mem
#print axioms pellet_exists_root_minpoly
#print axioms pelletCycleEquiv
#print axioms pellet_frob_sign
#print axioms pellet_of_vandermonde_descent
#print axioms pellet_norm_repeated
end
end TwinGoldFqt
