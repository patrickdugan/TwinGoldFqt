import TwinGoldFqt.MeanTail

/-! The squarefree polynomial totient in the Euler coefficients.
The CRT equivalence counts the actual coprime degree-bounded residues,
including the modulus one. -/
namespace TwinGoldFqt
noncomputable section
attribute [local instance] Classical.propDecidable
variable (K : Type*) [Field K] [Fintype K]

theorem coprime_squarefree_iff (g a : Polynomial K)
    (hm : g.Monic) (hs : Squarefree g) :
    IsCoprime a g ↔ ∀ P ∈ primeDivisors K g, ¬ P ∣ a := by
  constructor
  · intro hc P hp hd
    have h := primeDivisor_properties K g P hp
    exact h.2.1.not_isUnit (hc.isUnit_of_dvd' hd h.2.2)
  · intro hc
    have he := squarefree_monic_product K g hm hs
    have hprod : IsCoprime a (∏ P ∈ primeDivisors K g, P) := by
      apply IsCoprime.prod_right
      intro P hp
      exact ((primeDivisor_properties K g P hp).2.1.isCoprime_or_dvd a).resolve_right (hc P hp) |>.symm
    exact he ▸ hprod

theorem squarefree_residue_card (g : Polynomial K)
    (hm : g.Monic) (hs : Squarefree g) :
    (unitResidues K g).card =
      ∏ P ∈ primeDivisors K g, (Fintype.card K ^ P.natDegree - 1) := by
  classical
  let S := primeDivisors K g
  have hS : ∀ P ∈ S, P.Monic ∧ Irreducible P := fun P hP =>
    let hp := primeDivisor_properties K g P hP
    ⟨hp.1,hp.2.1⟩
  let m := completeModulus K S
  have hmg : m = g := squarefree_monic_product K g hm hs
  let e := completeCRT K S hS
  letI : ∀ P : S, Fintype (AdjoinRoot (P : Polynomial K)) :=
    fun P => quotientFintype K _ (hS P P.property).1
  letI : ∀ P : S, Fintype {x : AdjoinRoot (P : Polynomial K) // x ≠ 0} :=
    fun P => Fintype.ofFinite _
  let T := ∀ P : S, {x : AdjoinRoot (P : Polynomial K) // x ≠ 0}
  let encode : ↥(unitResidues K g) → T := fun a P =>
    ⟨e (AdjoinRoot.mk m a.val) P, by
      rw [completeCRT_mk]
      intro hz
      exact ((coprime_squarefree_iff K g a.val hm hs).mp
        (Finset.mem_filter.mp a.property).2 P P.property) (AdjoinRoot.mk_eq_zero.mp hz)⟩
  have hinj : Function.Injective encode := by
    intro a b he
    have hab : e (AdjoinRoot.mk m a.val) = e (AdjoinRoot.mk m b.val) := by
      funext P
      exact congrArg Subtype.val (congrFun he P)
    have hd : m ∣ a.val-b.val := AdjoinRoot.mk_eq_mk.mp (e.injective hab)
    rw [hmg] at hd
    apply Subtype.ext
    have ha := (Finset.mem_filter.mp a.property).1
    have hb := (Finset.mem_filter.mp b.property).1
    have h₁ := residue_remainder_unique K g a.val b.val hm hb hd
    have h₂ := residue_remainder_unique K g a.val a.val hm ha (by simp)
    exact h₂.symm.trans h₁
  have hsurj : Function.Surjective encode := by
    intro b
    let x : AdjoinRoot m := e.symm (fun P => (b P).val)
    obtain ⟨f,hf⟩ := AdjoinRoot.mk_surjective x
    let a := f %ₘ g
    have ha := residue_remainder_mem K g f hm
    have hd : g ∣ f-a := remainder_congr K g f hm
    have hma : AdjoinRoot.mk m a = x := by
      rw [← hf]
      symm
      apply AdjoinRoot.mk_eq_mk.mpr
      rw [hmg]
      exact hd
    have hx : e (AdjoinRoot.mk m a) = fun P => (b P).val := by
      rw [hma]
      exact e.apply_symm_apply _
    have hc : IsCoprime a g := by
      apply (coprime_squarefree_iff K g a hm hs).mpr
      intro P hp hdiv
      have heP := congrFun hx ⟨P,hp⟩
      rw [completeCRT_mk,AdjoinRoot.mk_eq_zero.mpr hdiv] at heP
      exact (b ⟨P,hp⟩).property heP.symm
    refine ⟨⟨a,Finset.mem_filter.mpr ⟨ha,hc⟩⟩,?_⟩
    funext P
    apply Subtype.ext
    exact congrFun hx P
  have hc := Fintype.card_congr (Equiv.ofBijective encode ⟨hinj,hsurj⟩)
  rw [Fintype.card_coe,Fintype.card_pi] at hc
  rw [hc]
  have hP : ∀ P : S, Fintype.card {x : AdjoinRoot (P : Polynomial K) // x ≠ 0} =
      Fintype.card K ^ (P : Polynomial K).natDegree - 1 := by
    intro P
    letI : Fact (P : Polynomial K).Monic := ⟨(hS P P.property).1⟩
    rw [Fintype.card_subtype_compl (fun x : AdjoinRoot (P : Polynomial K) => x = 0),
      Fintype.card_subtype_eq]
    have hcard : Fintype.card (AdjoinRoot (P : Polynomial K)) =
        Fintype.card K ^ (P : Polynomial K).natDegree := by
      calc
        _ = Fintype.card (Fin (P : Polynomial K).natDegree → K) :=
          Fintype.card_congr (residueEquiv K P Fact.out)
        _ = _ := by rw [Fintype.card_fun,Fintype.card_fin]
    rw [hcard]
  simp_rw [hP]
  change (∏ P ∈ S.attach, (Fintype.card K ^ (P : Polynomial K).natDegree - 1)) =
    ∏ P ∈ S, (Fintype.card K ^ P.natDegree - 1)
  exact Finset.prod_attach S (fun P : Polynomial K => Fintype.card K ^ P.natDegree - 1)

theorem squarefree_totient_product (g : Polynomial K)
    (hm : g.Monic) (hs : Squarefree g) :
    totient K g = ∏ P ∈ primeDivisors K g, (primeNorm K P - 1) := by
  classical
  change ((unitResidues K g).card : ℝ) = _
  rw [squarefree_residue_card K g hm hs,Nat.cast_prod]
  apply Finset.prod_congr rfl
  intro P _
  have hp : 1 ≤ Fintype.card K ^ P.natDegree := by
    have h : 0 < Fintype.card K := Fintype.card_pos
    exact Nat.succ_le_of_lt (pow_pos h _)
  rw [Nat.cast_sub hp,Nat.cast_one,Nat.cast_pow]
  rfl

#print axioms coprime_squarefree_iff
#print axioms squarefree_residue_card
#print axioms squarefree_totient_product
end
end TwinGoldFqt
