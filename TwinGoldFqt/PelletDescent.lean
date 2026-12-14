import TwinGoldFqt.PelletCycles
import TwinGoldFqt.NormRootProduct
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Fin

/-! Descent of the signed derivative norm-resultant to the square of
the actual root Vandermonde, followed by Pellet in odd characteristic.
This uses only the pinned root, norm and permutation APIs. -/
namespace TwinGoldFqt
noncomputable section
open Polynomial
open scoped BigOperators
variable (K : Type*) [Field K] [Fintype K]
variable (L : Type*) [Field L] [Algebra K L]

section Extension
variable (E : Type*) [Field E] [Algebra K E] [Algebra L E] [IsScalarTower K L E]

theorem aroots_map_of_split (f : Polynomial K) (hs : f.Splits (algebraMap K L)) :
    (f.aroots L).map (algebraMap L E) = f.aroots E := by
  have h := Polynomial.roots_map (algebraMap L E)
    ((Polynomial.splits_id_iff_splits (algebraMap K L)).mpr hs)
  change (f.map (algebraMap K L)).roots.map (algebraMap L E) =
    (f.map (algebraMap K E)).roots
  rw [← h,Polynomial.map_map,← IsScalarTower.algebraMap_eq K L E]

theorem rootValueProd_map_of_split (f g : Polynomial K) (hs : f.Splits (algebraMap K L)) :
    algebraMap L E (rootValueProd K L f g) = rootValueProd K E f g := by
  have hv : ∀ x : L, algebraMap L E (g.eval₂ (algebraMap K L) x) =
      g.eval₂ (algebraMap K E) (algebraMap L E x) := by
    intro x
    exact (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom K L E) x g).symm
  unfold rootValueProd
  rw [map_multiset_prod,← aroots_map_of_split K L E f hs]
  simp only [Multiset.map_map,Function.comp_apply,hv]

end Extension

/-- The full norm root product can be evaluated in any splitting
extension, by comparing in its algebraic closure. -/
theorem normResultant_map_of_split (f g : Polynomial K) (hf : f ≠ 0)
    (hs : f.Splits (algebraMap K L)) :
    algebraMap K L (normResultant K f g) =
      (algebraMap K L f.leadingCoeff)^g.natDegree * rootValueProd K L f g := by
  let E := AlgebraicClosure L
  -- Mathlib supplies the compatible restricted scalar actions on AlgebraicClosure L.
  letI : IsScalarTower K L E := inferInstance
  apply (algebraMap L E).injective
  rw [map_mul,map_pow,rootValueProd_map_of_split K L E f g hs]
  simp only [← IsScalarTower.algebraMap_apply K L E]
  exact normResultant_eq_full_root_product K E f g hf

/-- A numbering of the roots of a separable polynomial gives its
whole root multiset, with every root present exactly once. -/
theorem aroots_numbering (f : Polynomial K) (hsep : f.Separable)
    (e : Fin f.natDegree ≃ f.rootSet L) :
    f.aroots L = (Finset.univ : Finset (Fin f.natDegree)).val.map
      (fun i => (e i).val) := by
  classical
  have hn : (f.aroots L).Nodup := Polynomial.nodup_roots hsep.map
  have hm : ((Finset.univ : Finset (Fin f.natDegree)).val.map
      (fun i => (e i).val)).Nodup :=
    Finset.univ.nodup.map (fun i j h => e.injective (Subtype.ext h))
  apply (Multiset.Nodup.ext hn hm).mpr
  intro x
  constructor
  · intro hx
    let z : f.rootSet L := ⟨x,Polynomial.mem_rootSet.mpr (Polynomial.mem_aroots.mp hx)⟩
    refine Multiset.mem_map.mpr ⟨e.symm z,Finset.mem_val.mpr (Finset.mem_univ _),?_⟩
    change (e (e.symm z)).val = x
    rw [e.apply_symm_apply] <;> rfl
  · intro hx
    obtain ⟨i,_,hi⟩ := Multiset.mem_map.mp hx
    rw [← hi]
    exact Polynomial.mem_aroots.mpr (Polynomial.mem_rootSet.mp (e i).property)

theorem derivative_at_numbering (f : Polynomial K) (hf : f.Monic)
    (hsep : f.Separable) (hs : f.Splits (algebraMap K L))
    (e : Fin f.natDegree ≃ f.rootSet L) (i : Fin f.natDegree) :
    f.derivative.eval₂ (algebraMap K L) (e i).val =
      ∏ j ∈ Finset.univ.erase i, ((e i).val-(e j).val) := by
  classical
  let r : Fin f.natDegree → L := fun j => (e j).val
  have hr : Function.Injective r := fun a b h => e.injective (Subtype.ext h)
  have hroot : r i ∈ f.aroots L :=
    Polynomial.mem_aroots.mpr (Polynomial.mem_rootSet.mp (e i).property)
  have he : ((f.aroots L).erase (r i)) =
      ((Finset.univ : Finset (Fin f.natDegree)).erase i).val.map r := by
    rw [aroots_numbering K L f hsep e,Finset.erase_val]
    exact (Multiset.map_erase r hr i Finset.univ.val).symm
  change aeval (r i) f.derivative = ∏ j ∈ Finset.univ.erase i, (r i - r j)
  rw [Polynomial.aeval_root_derivative_of_splits hf hs hroot,he,Multiset.map_map] <;> rfl

/-- Pair the two ordered differences for each unordered pair. This
is the discriminant sign identity, including degree zero. -/
theorem derivative_root_product_vandermonde (f : Polynomial K) (hf : f.Monic)
    (hsep : f.Separable) (hs : f.Splits (algebraMap K L))
    (e : Fin f.natDegree ≃ f.rootSet L) :
    rootValueProd K L f f.derivative =
      (-1 : L)^(f.natDegree*(f.natDegree-1)/2) *
        (Matrix.vandermonde (fun i => (e i).val)).det^2 := by
  classical
  let r : Fin f.natDegree → L := fun i => (e i).val
  have hcount : (∑ i : Fin f.natDegree,(Finset.Ioi i).card) =
      f.natDegree*(f.natDegree-1)/2 := by
    simp only [Fin.card_Ioi,Fin.sum_univ_eq_sum_range
      (fun i : ℕ => f.natDegree-1-i)]
    rw [Finset.sum_range_reflect (fun i : ℕ => i),Finset.sum_range_id]
  have hconst : (∏ i : Fin f.natDegree,(-1 : L)^(Finset.Ioi i).card) =
      (-1 : L)^(f.natDegree*(f.natDegree-1)/2) := by
    rw [Finset.prod_pow_eq_pow_sum,hcount]
  have hsq : (∏ i : Fin f.natDegree, ∏ j ∈ Finset.Ioi i, (r j - r i)^2) =
      (∏ i : Fin f.natDegree, ∏ j ∈ Finset.Ioi i, (r j - r i))^2 := by
    calc
      _ = ∏ i : Fin f.natDegree, (∏ j ∈ Finset.Ioi i, (r j - r i))^2 := by
        apply Finset.prod_congr rfl
        intro i _
        exact Finset.prod_pow (Finset.Ioi i) 2 (fun j => r j - r i)
      _ = _ := Finset.prod_pow Finset.univ 2 (fun i : Fin f.natDegree =>
        ∏ j ∈ Finset.Ioi i, (r j - r i))
  calc
    _ = ∏ i : Fin f.natDegree, f.derivative.eval₂ (algebraMap K L) (r i) := by
      unfold rootValueProd
      rw [aroots_numbering K L f hsep e,Multiset.map_map] <;> rfl
    _ = ∏ i : Fin f.natDegree, ∏ j ∈ Finset.univ.erase i, (r i - r j) := by
      apply Finset.prod_congr rfl
      intro i _
      exact derivative_at_numbering K L f hf hsep hs e i
    _ = ∏ i : Fin f.natDegree, ∏ j ∈ Finset.Ioi i,(r i-r j)*(r j-r i) := by
      have hoff := (Finset.prod_prod_Ioi_mul_eq_prod_prod_off_diag
        (fun i j : Fin f.natDegree => r j-r i)).symm
      simp only [Finset.compl_singleton] at hoff
      refine Eq.trans ?_ hoff
      apply Finset.prod_congr rfl
      intro i _
      apply Finset.prod_congr
      · ext j
        simp only [Finset.mem_erase,Finset.mem_univ,and_true]
      · intro j _
        rfl
    _ = ∏ i : Fin f.natDegree, ∏ j ∈ Finset.Ioi i,(-1 : L)*(r j-r i)^2 := by
      apply Finset.prod_congr rfl
      intro i _
      apply Finset.prod_congr rfl
      intro j _
      ring
    _ = _ := by
      simp only [Finset.prod_mul_distrib,Finset.prod_const,hconst,hsq]
      rw [Matrix.det_vandermonde]

/-- The signed norm derivative is the discriminant in the splitting
field. There is no separate discriminant axiom. -/
theorem signed_norm_derivative_map (f : Polynomial K) (hf : f.Monic)
    (hsep : f.Separable) (hs : f.Splits (algebraMap K L))
    (e : Fin f.natDegree ≃ f.rootSet L) :
    algebraMap K L ((-1 : K)^(f.natDegree*(f.natDegree-1)/2) *
      normResultant K f f.derivative) =
      (Matrix.vandermonde (fun i => (e i).val)).det^2 := by
  rw [map_mul,map_pow,map_neg,map_one,normResultant_map_of_split K L f f.derivative hf.ne_zero hs,
    hf.leadingCoeff,map_one,one_pow,one_mul,
    derivative_root_product_vandermonde K L f hf hsep hs e]
  have he (m : ℕ) : (-1 : L)^m * (-1 : L)^m = 1 := by
    rw [← mul_pow]
    simp
  rw [← mul_assoc,he,one_mul]

/-- The exact existing PelletIdentity for the concrete norm-resultant.
The squarefree branch constructs its splitting field and root
numbering; the repeated-factor branch has already been proved. -/
theorem pellet_norm_proved [DecidableEq K] :
    PelletIdentity K (normResultant K) := by
  classical
  intro hodd f hf hn
  by_cases hsq : Squarefree f
  · let E := f.SplittingField
    have hs : f.Splits (algebraMap K E) := Polynomial.SplittingField.splits f
    have hsep : f.Separable := PerfectField.separable_iff_squarefree.mpr hsq
    let e : Fin f.natDegree ≃ f.rootSet E :=
      (Fintype.equivFinOfCardEq (Polynomial.card_rootSet_eq_natDegree hsep hs)).symm
    exact pellet_of_vandermonde_descent K E hodd f hf hsep hs _ e
      (signed_norm_derivative_map K E f hf hsep hs e)
  · exact pellet_norm_repeated K f hf hsq

#print axioms aroots_map_of_split
#print axioms rootValueProd_map_of_split
#print axioms normResultant_map_of_split
#print axioms aroots_numbering
#print axioms derivative_at_numbering
#print axioms derivative_root_product_vandermonde
#print axioms signed_norm_derivative_map
#print axioms pellet_norm_proved
end
end TwinGoldFqt
