import TwinGoldFqt.NormResultant

/-! Compare the existing residue-field norm with the actual roots of
an irreducible polynomial. This uses finite separable extension norm
theory already in Mathlib, with no discriminant or resultant
reciprocity postulate. -/
namespace TwinGoldFqt
noncomputable section
variable (K : Type*) [Field K] [Fintype K]
variable (L : Type*) [Field L] [Algebra K L]

/-- The embedding sends the universal root to an actual root; the
inverse evaluates the quotient at that root. -/
def adjoinRootEmbeddingEquiv (P : Polynomial K) (hP : P ≠ 0) :
    (AdjoinRoot P →ₐ[K] L) ≃ P.rootSet L where
  toFun σ := ⟨σ (AdjoinRoot.root P), Polynomial.mem_rootSet.mpr
    ⟨hP,AdjoinRoot.aeval_algHom_eq_zero P σ⟩⟩
  invFun x := AdjoinRoot.liftAlgHom P (Algebra.ofId K L) x.val (Polynomial.mem_rootSet.mp x.property).2
  left_inv σ := by
    change AdjoinRoot.liftAlgHom P (Algebra.ofId K L) (σ (AdjoinRoot.root P)) _ = σ
    exact AdjoinRoot.liftAlgHom_eq_algHom P σ
  right_inv x := by
    apply Subtype.ext
    change AdjoinRoot.liftAlgHom P (Algebra.ofId K L) x.val _ (AdjoinRoot.root P) = x.val
    exact AdjoinRoot.liftAlgHom_root P (Algebra.ofId K L) _ _

theorem adjoinRoot_embedding_eval (P g : Polynomial K)
    (σ : AdjoinRoot P →ₐ[K] L) :
    σ (AdjoinRoot.mk P g) =
      g.eval₂ (algebraMap K L) (σ (AdjoinRoot.root P)) := by
  calc
    _ = AdjoinRoot.liftAlgHom P (Algebra.ofId K L) (σ (AdjoinRoot.root P))
        (AdjoinRoot.aeval_algHom_eq_zero P σ) (AdjoinRoot.mk P g) :=
      congrArg (fun τ : AdjoinRoot P →ₐ[K] L => τ (AdjoinRoot.mk P g))
        (AdjoinRoot.liftAlgHom_eq_algHom P σ).symm
    _ = _ := rfl

/-- In an algebraically closed extension, the norm is exactly the
product over the distinct roots of the monic irreducible modulus.
Finite fields are perfect, so this is also its full root multiset. -/
theorem residueNorm_eq_rootSet_product [IsAlgClosed L] (P g : Polynomial K)
    (hm : P.Monic) (hi : Irreducible P) :
    algebraMap K L (residueNorm K P g) =
      ∏ x : P.rootSet L, g.eval₂ (algebraMap K L) x.val := by
  classical
  letI : Fact (Irreducible P) := ⟨hi⟩
  letI : FiniteDimensional K (AdjoinRoot P) := hm.finite_adjoinRoot
  unfold residueNorm
  calc
    _ = ∏ σ : AdjoinRoot P →ₐ[K] L, σ (AdjoinRoot.mk P g) :=
      Algebra.norm_eq_prod_embeddings K L (AdjoinRoot.mk P g)
    _ = _ := Fintype.prod_equiv (adjoinRootEmbeddingEquiv K L P hm.ne_zero)
      (fun σ => σ (AdjoinRoot.mk P g))
      (fun x => g.eval₂ (algebraMap K L) x.val)
      (fun σ => adjoinRoot_embedding_eval K L P g σ)

/-- Transport the concrete norm-product resultant into the chosen
splitting extension, keeping the leading coefficient and multiplicities.
This works for nonmonic and nonsquarefree first arguments as well. -/
theorem normResultant_map_root_sets [IsAlgClosed L] (f g : Polynomial K) :
    algebraMap K L (normResultant K f g) =
      (algebraMap K L f.leadingCoeff)^g.natDegree *
        ∏ P ∈ primeDivisors K f,
          (∏ x : P.rootSet L, g.eval₂ (algebraMap K L) x.val)^factorMultiplicity K f P := by
  classical
  unfold normResultant
  simp only [map_mul,map_pow,map_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro P hP
  have hp := primeDivisor_properties K f P hP
  rw [residueNorm_eq_rootSet_product K L P g hp.1 hp.2.1]

#print axioms adjoinRootEmbeddingEquiv
#print axioms adjoinRoot_embedding_eval
#print axioms residueNorm_eq_rootSet_product
#print axioms normResultant_map_root_sets
end
end TwinGoldFqt
