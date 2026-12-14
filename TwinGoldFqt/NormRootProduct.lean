import TwinGoldFqt.NormRootBridge

/-! Complete root multiset expression of the concrete norm-resultant.
Leading coefficients and multiplicities are kept, including constants.
No assumption of reciprocity or a discriminant theorem is used. -/
namespace TwinGoldFqt
noncomputable section
open Polynomial
variable (K : Type*) [Field K] [Fintype K]
variable (L : Type*) [Field L] [Algebra K L]

def rootValueProd (f g : Polynomial K) : L :=
  ((f.aroots L).map (fun x => g.eval₂ (algebraMap K L) x)).prod

theorem rootValueProd_mul (f h g : Polynomial K) (hf : f ≠ 0) (hh : h ≠ 0) :
    rootValueProd K L (f*h) g = rootValueProd K L f g * rootValueProd K L h g := by
  unfold rootValueProd
  rw [Polynomial.aroots_mul (mul_ne_zero hf hh),Multiset.map_add,Multiset.prod_add]

theorem rootValueProd_pow (f g : Polynomial K) (hf : f ≠ 0) (n : ℕ) :
    rootValueProd K L (f^n) g = (rootValueProd K L f g)^n := by
  induction n with
  | zero => simp [rootValueProd]
  | succ n ih => rw [pow_succ,rootValueProd_mul K L _ _ _ (pow_ne_zero _ hf) hf,ih,pow_succ]

theorem rootValueProd_C_mul (f g : Polynomial K) (c : K) (hc : c ≠ 0) :
    rootValueProd K L (Polynomial.C c*f) g = rootValueProd K L f g := by
  unfold rootValueProd
  rw [Polynomial.aroots_C_mul f hc]

theorem rootValueProd_finite_product {ι : Type*} (S : Finset ι)
    (f : ι → Polynomial K) (g : Polynomial K) (hf : ∀ i ∈ S, f i ≠ 0) :
    rootValueProd K L (∏ i ∈ S,f i) g = ∏ i ∈ S,rootValueProd K L (f i) g := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [rootValueProd]
  | @insert i S hi ih =>
    have hrest : ∀ j ∈ S,f j ≠ 0 := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi,Finset.prod_insert hi,
      rootValueProd_mul K L _ _ _ (hf i (Finset.mem_insert_self _ _))
        (Finset.prod_ne_zero_iff.mpr hrest),ih hrest]

/-- In a perfect field every irreducible root occurs once. Convert
the norm-over-embeddings result to the root multiset product. -/
theorem residueNorm_eq_aroots_product [IsAlgClosed L] (P g : Polynomial K)
    (hm : P.Monic) (hi : Irreducible P) :
    algebraMap K L (residueNorm K P g) = rootValueProd K L P g := by
  classical
  let S := (P.aroots L).toFinset
  let e : P.rootSet L ≃ ↥S := {
    toFun := fun x => ⟨x.val,by
      change x.val ∈ (P.aroots L).toFinset
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_aroots).mpr
        (Polynomial.mem_rootSet.mp x.property))⟩
    invFun := fun x => ⟨x.val,by
      apply Polynomial.mem_rootSet.mpr
      exact Polynomial.mem_aroots.mp (Multiset.mem_toFinset.mp x.property)⟩
    left_inv := fun x => Subtype.ext rfl
    right_inv := fun x => Subtype.ext rfl }
  have hnd : (P.aroots L).Nodup :=
    Polynomial.nodup_roots (PerfectField.separable_of_irreducible hi).map
  rw [residueNorm_eq_rootSet_product K L P g hm hi]
  calc
    _ = ∏ x : ↥S, g.eval₂ (algebraMap K L) x.val :=
      Fintype.prod_equiv e _ _ (fun _ => rfl)
    _ = ∏ x ∈ S, g.eval₂ (algebraMap K L) x := by
      change (∏ x ∈ S.attach,g.eval₂ (algebraMap K L) x.val) = _
      exact Finset.prod_attach S (fun x : L => g.eval₂ (algebraMap K L) x)
    _ = _ := by
      unfold S rootValueProd
      rw [Finset.prod_eq_multiset_prod,Multiset.toFinset_val,Multiset.dedup_eq_self.mpr hnd]

/-- The existing norm-product definition maps to the full classical
root product, retaining the leading coefficient for nonmonic f. -/
theorem normResultant_eq_full_root_product [IsAlgClosed L] (f g : Polynomial K)
    (hf : f ≠ 0) :
    algebraMap K L (normResultant K f g) =
      (algebraMap K L f.leadingCoeff)^g.natDegree * rootValueProd K L f g := by
  classical
  have hfac := factor_product K f
  rw [factorSupport_eq_primeDivisors K f hf] at hfac
  have hroot : rootValueProd K L f g =
      ∏ P ∈ primeDivisors K f, (rootValueProd K L P g)^factorMultiplicity K f P := by
    calc
      _ = rootValueProd K L (Polynomial.C f.leadingCoeff *
          (∏ P ∈ primeDivisors K f,P^factorMultiplicity K f P)) g :=
        congrArg (fun a => rootValueProd K L a g) hfac.symm
      _ = rootValueProd K L (∏ P ∈ primeDivisors K f,P^factorMultiplicity K f P) g :=
        rootValueProd_C_mul K L _ _ _ (Polynomial.leadingCoeff_ne_zero.mpr hf)
      _ = ∏ P ∈ primeDivisors K f,rootValueProd K L (P^factorMultiplicity K f P) g :=
        rootValueProd_finite_product K L _ _ _ (fun P hP =>
          pow_ne_zero _ (primeDivisor_properties K f P hP).1.ne_zero)
      _ = _ := by
        apply Finset.prod_congr rfl
        intro P hP
        exact rootValueProd_pow K L P g (primeDivisor_properties K f P hP).1.ne_zero _
  unfold normResultant
  simp only [map_mul,map_pow,map_prod]
  rw [hroot]
  congr 1
  apply Finset.prod_congr rfl
  intro P hP
  have hp := primeDivisor_properties K f P hP
  rw [residueNorm_eq_aroots_product K L P g hp.1 hp.2.1]

def pairRootProd (A B : Multiset L) : L :=
  (A.map (fun a => (B.map (fun b => a-b)).prod)).prod

/-- Reversal of every ordered pair accounts for the whole sign,
with multiplicities and without a nonzero-difference hypothesis. -/
theorem pairRootProd_swap (A B : Multiset L) :
    pairRootProd L A B = (-1 : L)^(A.card*B.card)*pairRootProd L B A := by
  unfold pairRootProd
  have he (a : L) : (B.map (fun b => a-b)).prod =
      (-1 : L)^B.card * (B.map (fun b => b-a)).prod := by
    have h : (fun b : L => a-b) = fun b => (-1 : L)*(b-a) := by funext b; ring
    rw [h,Multiset.prod_map_mul]
    simp
  simp_rw [he]
  rw [Multiset.prod_map_mul]
  have hs : (A.map (fun _ => (-1 : L)^B.card)).prod = (-1 : L)^(A.card*B.card) := by
    simp [← pow_mul,Nat.mul_comm]
  rw [hs]
  congr 1
  exact Multiset.prod_map_prod_map A B

theorem rootValueProd_split_eval [IsAlgClosed L] (f g : Polynomial K) :
    rootValueProd K L f g =
      (algebraMap K L g.leadingCoeff)^f.natDegree *
        pairRootProd L (f.aroots L) (g.aroots L) := by
  have hf : f.natDegree = (f.aroots L).card := by
    simpa [Polynomial.aroots] using (IsAlgClosed.splits (f.map (algebraMap K L))).natDegree_eq_card_roots
  have he (x : L) : g.eval₂ (algebraMap K L) x =
      algebraMap K L g.leadingCoeff * ((g.aroots L).map (fun a => x-a)).prod := by
    exact (IsAlgClosed.splits (g.map (algebraMap K L))).aeval_eq_prod_aroots x
  unfold rootValueProd pairRootProd
  simp_rw [he]
  rw [Multiset.prod_map_mul]
  congr 1
  simp only [Multiset.map_const',Multiset.prod_replicate]
  exact congrArg (fun n : ℕ => (algebraMap K L g.leadingCoeff)^n) hf.symm

/-- Reciprocity for the actual norm-resultant, including shared roots,
nonmonic arguments, and nonzero constants. -/
theorem normResultant_reciprocity (f g : Polynomial K) (hf : f ≠ 0) (hg : g ≠ 0) :
    normResultant K f g = (-1 : K)^(f.natDegree*g.natDegree)*normResultant K g f := by
  let E := AlgebraicClosure K
  apply (algebraMap K E).injective
  rw [normResultant_eq_full_root_product K E f g hf,map_mul,map_pow,map_neg,map_one,
    normResultant_eq_full_root_product K E g f hg,
    rootValueProd_split_eval K E f g,rootValueProd_split_eval K E g f,
    pairRootProd_swap E (f.aroots E) (g.aroots E)]
  have hfc : (f.aroots E).card = f.natDegree :=
    by simpa [Polynomial.aroots] using (IsAlgClosed.splits (f.map (algebraMap K E))).natDegree_eq_card_roots.symm
  have hgc : (g.aroots E).card = g.natDegree :=
    by simpa [Polynomial.aroots] using (IsAlgClosed.splits (g.map (algebraMap K E))).natDegree_eq_card_roots.symm
  rw [hfc,hgc]
  ring

theorem normResultant_laws_proved : ClassicalResultantLaws K (normResultant K) :=
  normResultant_laws_of_reciprocity K (normResultant_reciprocity K)

#print axioms rootValueProd_mul
#print axioms rootValueProd_pow
#print axioms rootValueProd_C_mul
#print axioms rootValueProd_finite_product
#print axioms residueNorm_eq_aroots_product
#print axioms normResultant_eq_full_root_product
#print axioms pairRootProd_swap
#print axioms rootValueProd_split_eval
#print axioms normResultant_reciprocity
#print axioms normResultant_laws_proved
end
end TwinGoldFqt
