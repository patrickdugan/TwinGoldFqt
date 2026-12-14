import TwinGoldFqt.ExpansionLocal

/-! A surviving odd prime outside the target and the overlap provides a
nonempty primitive modulus in every consistent term. -/
namespace TwinGoldFqt
noncomputable section
open Polynomial
open scoped Classical
variable (K : Type*) [Field K] [Fintype K]

omit [Fintype K] in
theorem hole_congruence (T : K[X]) (r s : K[X] → K[X]) (e f : K[X] → ℕ)
    (P₀ : K[X]) (he : e P₀%2 = 1) (hf : f P₀ = 0) (ht : ¬ P₀ ∣ T)
    (i : K[X] × Bool) (Z : K[X]) (h : splitHoles K T r s e f i Z) :
    i.1 ≠ P₀ ∧ ∀ Y, splitHoles K T r s e f i Y ↔ i.1 ∣ Y-Z := by
  have hh (P a : K[X]) (hz : P ∣ Z-a) (Y : K[X]) : P ∣ Y-a ↔ P ∣ Y-Z := by
    constructor
    · intro h'
      simpa using dvd_sub h' hz
    · intro h'
      simpa using dvd_add h' hz
  rcases i with ⟨P,_|_⟩
  · change evenHole (f P) ∧ P ∣ Z-s P at h
    exact ⟨by intro h'; change P = P₀ at h'; subst P; simp [hf,evenHole] at h,
      fun Y => (and_iff_right h.1).trans (hh P _ h.2 Y)⟩
  · change (P ∣ T ∨ evenHole (e P)) ∧ P ∣ Z-r P at h
    exact ⟨by intro h'; change P = P₀ at h'; subst P; simp [he,ht,evenHole] at h,
      fun Y => (and_iff_right h.1).trans (hh P _ h.2 Y)⟩

theorem active_dvd (D Q P : K[X]) (hD : D ≠ 0) (hp : P.Monic ∧ Irreducible P)
    (he : 0 < localExponent K D Q P) : P ∣ D ∧ IsCoprime P Q := by
  unfold localExponent at he
  split_ifs at he with hh
  · omega
  exact ⟨(multiplicity_positive_iff K D P hD hp.1 hp.2).mp he,hp.2.coprime_iff_not_dvd.mpr hh⟩

theorem local_product_expansion (p n d t : ℕ) [CharP K p] (hp : p.Prime)
    (Q B u v T W D E : K[X]) (hD : D ≠ 0) (hE : E ≠ 0) (hT : T ≠ 0)
    (hdeg : D.natDegree + E.natDegree ≤ 2*n+2*(d/100))
    (hF : (D*E*T).natDegree ≤ 4*n) (c : ℝ) (hc : |c| ≤ 1)
    (U : Finset K[X]) (hU : U ⊆ primeDivisors K (D*E*T))
    (hu : (completeModulus K U).natDegree ≤ t/100)
    (hsep : ∀ P ∈ primeDivisors K (D*E*T) \ U,
      localExponent K D Q P = 0 ∨ localExponent K E B P = 0)
    (P₀ : K[X]) (h₀ : P₀ ∈ primeDivisors K (D*E*T) \ U)
    (he : localExponent K D Q P₀ % 2 = 1) (hf : localExponent K E B P₀ = 0)
    (ht : ¬ P₀ ∣ T) :
    PrimitiveExpansion K n d t (∑ Z ∈ residues K t,
      c * ∏ P ∈ primeDivisors K (D*E*T), fiberLocalAt K P Q B u v T W D E Z p hp) := by
  let S := primeDivisors K (D*E*T)
  let V := S \ U
  let r := fun P => liftedRoot K P Q u W p hp
  let s := fun P => liftedRoot K P B v W p hp
  let e := localExponent K D Q
  let f := localExponent K E B
  let A := V.filter (fun P => hasSign (e P) (f P))
  let R := signRoot K r s e
  let I := V ×ˢ (Finset.univ : Finset Bool)
  let H := splitHoles K T r s e f
  let w := fun P Z => fiberLocalAt K P Q B u v T W D E Z p hp
  let g := fun Z => c * ∏ P ∈ U, w P Z
  have hs (P) (h : P ∈ S) : P.Monic ∧ Irreducible P :=
    ⟨(primeDivisor_properties K _ _ h).1,(primeDivisor_properties K _ _ h).2.1⟩
  have hv : V ⊆ S := Finset.sdiff_subset
  have ha : A ⊆ V := Finset.filter_subset _ _
  have hA (P) (h : P ∈ A) := hs P (hv (ha h))
  have hm : completeModulus K A ∣ D*E := by
    apply (modulus_dvd K A hA _).mpr
    intro P hP
    rcases (Finset.mem_filter.mp hP).2 with h|h
    · exact dvd_mul_of_dvd_left (active_dvd K D Q P hD (hA _ hP)
        (show 0 < e P by omega)).1 _
    · exact dvd_mul_of_dvd_right (active_dvd K E B P hE (hA _ hP)
        (show 0 < f P by omega)).1 _
  have hm' := (natDegree_le_of_dvd hm (mul_ne_zero hD hE)).trans
    (natDegree_mul_le.trans hdeg)
  have hprod (Z) : c * (∏ P ∈ S, w P Z) = g Z * signProduct K A R Z * excludes K I H Z := by
    rw [← Finset.prod_sdiff hU]
    have hv' : (∏ P ∈ V, w P Z) = signProduct K A R Z * excludes K I H Z := by
      unfold signProduct excludes A I
      rw [Finset.prod_filter,Finset.prod_product,← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun P hP => fiber_factor_holes K P Q B u v T W D E Z p hp
        (hs _ (hv hP)) (hsep _ hP)
    change c * ((∏ P ∈ V, w P Z) * ∏ P ∈ U, w P Z) = _
    rw [hv']
    unfold g; ring
  change PrimitiveExpansion K n d t (∑ Z ∈ residues K t, c * ∏ P ∈ S, w P Z)
  simp_rw [hprod]
  apply expansion_of_exclusions K n d t _ (mul_ne_zero (mul_ne_zero hD hE) hT) hF U
    (fun P h => hs P (hU h)) hu A hA hm' R P₀ (Finset.mem_filter.mpr ⟨h₀,Or.inl he⟩)
    (Finset.mem_sdiff.mp h₀).2 I Prod.fst H _ _ (fun i _ => hole_congruence K T r s e f P₀ he hf ht i) g
  · intro Z
    unfold g
    rw [abs_mul]
    apply (mul_le_of_le_one_left (abs_nonneg _) hc).trans
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun P hP =>
      (fiber_local_properties K P Q B u v T W D E p hp (hs _ (hU hP))).1 Z
  · intro Z Y h
    unfold g
    congr 1
    apply Finset.prod_congr rfl
    intro P hP
    exact (fiber_local_properties K P Q B u v T W D E p hp (hs _ (hU hP))).2 Z Y
      (dvd_trans (Finset.dvd_prod_of_mem (fun X => X) hP) h)
  · rw [Finset.card_product,Finset.card_univ,Fintype.card_bool]
    exact Nat.mul_le_mul (Finset.card_le_card hv) (by decide)
  · exact fun i hi => hs _ (hv (Finset.mem_product.mp hi).1)

theorem regular_product_expansion (p n d t : ℕ) [CharP K p] (hp : p.Prime)
    (Q B u v T W D E : K[X]) (hQ : Q ≠ 0) (hE : E ≠ 0) (hT : T ≠ 0)
    (hD : derivativeNumerator K Q u W.derivative = D)
    (hdiv : E ∣ derivativeNumerator K B v W.derivative)
    (hr : splitRegular K (t/100) Q B u v (Q*T) W.derivative)
    (hdeg : D.natDegree + E.natDegree ≤ 2*n+2*(d/100))
    (hF : (D*E*T).natDegree ≤ 4*n) (c : ℝ) (hc : |c| ≤ 1) :
    PrimitiveExpansion K n d t (∑ Z ∈ residues K t,
      c * ∏ P ∈ primeDivisors K (D*E*T), fiberLocalAt K P Q B u v T W D E Z p hp) := by
  obtain ⟨hl,ho⟩ := hr
  rw [canonicalDegreeLabel,hD] at hl
  split_ifs at hl with hz
  · omega
  let S := primeDivisors K (D*E*T)
  let U := S.filter (fun P => 0 < localExponent K D Q P ∧ 0 < localExponent K E B P)
  have hs (P) (h : P ∈ S) : P.Monic ∧ Irreducible P :=
    ⟨(primeDivisor_properties K _ _ h).1,(primeDivisor_properties K _ _ h).2.1⟩
  have hU : U ⊆ S := Finset.filter_subset _ _
  have hu (P) (h : P ∈ U) := hs P (hU h)
  have hu₁ (P) (h : P ∈ U) := active_dvd K D Q P hz (hu P h) (Finset.mem_filter.mp h).2.1
  have hu₂ (P) (h : P ∈ U) := active_dvd K E B P hE (hu P h) (Finset.mem_filter.mp h).2.2
  have hm := completeModulus_monic K U hu
  have hsmall : (completeModulus K U).natDegree < t/100 := by
    by_contra! h
    apply ho
    refine ⟨completeModulus K U,hm,squarefree_monic_prime_product K U (fun P hh =>
      ⟨(hu P hh).1,(hu P hh).2.prime⟩),IsCoprime.prod_left (fun P hh => (hu₁ P hh).2),h,?_,?_⟩
    · rw [hD]
      exact (modulus_dvd K U hu _).mpr fun P hh => (hu₁ P hh).1
    · exact (modulus_dvd K U hu _).mpr fun P hh => dvd_trans (hu₂ P hh).1 hdiv
  have hn : ¬ ordinaryFactors K (Q*T) D ⊆ U := by
    intro h
    have hgood (P) (hh : P ∈ ordinaryFactors K (Q*T) D) := hu P (h hh)
    exact (natDegree_le_of_dvd (modulus_mono K _ _ hgood h) hm.ne_zero).not_gt
      (lt_trans hsmall hl)
  obtain ⟨P,hP,hnot⟩ := Finset.not_subset.mp hn
  obtain ⟨hmP,hiP,hodd,hq,ht⟩ := ordinary_prime_data K Q T D P hQ hT hP
  have hp' : P ∈ S := by
    have hd := (multiplicity_positive_iff K D P hz hmP hiP).mp (by omega)
    exact (primeDivisor_mem_iff K P _ (mul_ne_zero (mul_ne_zero hz hE) hT) hmP hiP).mpr
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd E) T)
  have he : localExponent K D Q P % 2 = 1 := by simpa [localExponent,hq] using hodd
  have sep : ∀ R ∈ S \ U, localExponent K D Q R = 0 ∨ localExponent K E B R = 0 := by
    intro R hR
    obtain ⟨hh,h'⟩ := Finset.mem_sdiff.mp hR
    by_contra! hbad
    exact h' (Finset.mem_filter.mpr ⟨hh,Nat.pos_of_ne_zero hbad.1,Nat.pos_of_ne_zero hbad.2⟩)
  have h₀ := Finset.mem_sdiff.mpr (show P ∈ S ∧ P ∉ U from ⟨hp',hnot⟩)
  exact local_product_expansion K p n d t hp Q B u v T W D E hz hE hT hdeg hF c hc U
    hU hsmall.le sep P h₀ he ((sep P h₀).resolve_left (by omega)) ht

#print axioms hole_congruence
#print axioms active_dvd
#print axioms local_product_expansion
#print axioms regular_product_expansion
end
end TwinGoldFqt
