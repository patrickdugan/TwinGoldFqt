import TwinGoldFqt.ExpansionSlice

/-! Expand forbidden classes by inclusion-exclusion. Repeated constraints
are permitted, including two different residues at the same prime. -/
namespace TwinGoldFqt
noncomputable section
open Polynomial
open scoped Classical
variable (K : Type*) [Field K] [Fintype K]

theorem modulus_mono (U V : Finset K[X]) (hU : ∀ P ∈ U, P.Monic ∧ Irreducible P)
    (h : U ⊆ V) : completeModulus K U ∣ completeModulus K V :=
  (modulus_dvd K U hU _).mpr fun _ hp => Finset.dvd_prod_of_mem (fun P => P) (h hp)

theorem congruence_piece {ι : Type*} (n d t : ℕ)
    (B : Finset K[X]) (hB : ∀ P ∈ B, P.Monic ∧ Irreducible P) (hb : (completeModulus K B).natDegree ≤ t/100)
    (A : Finset K[X]) (hA : ∀ P ∈ A, P.Monic ∧ Irreducible P)
    (hd : (completeModulus K A).natDegree ≤ 2*n+2*(d/100))
    (r : K[X] → K[X]) (P₀ : K[X]) (h₀ : P₀ ∈ A) (hkeep : P₀ ∉ B)
    (I : Finset ι) (P : ι → K[X]) (D : ι → K[X] → Prop)
    (hp : ∀ i ∈ I, (P i).Monic ∧ Irreducible (P i))
    (hD : ∀ i ∈ I, ∀ z, D i z → P i ≠ P₀ ∧ ∀ y, D i y ↔ P i ∣ y-z)
    (a : K[X]) (c : ℝ) (hc : |c| ≤ 1) :
    let L := completeModulus K B
    LocalSignPiece K n d t L.natDegree
      (∑ Z ∈ (residues K t).filter (fun Z => L ∣ Z-a ∧ ∀ i ∈ I, D i Z),
        c * signProduct K A r Z) := by
  intro L
  by_cases hx : ∃ z, L ∣ z-a ∧ ∀ i ∈ I, D i z
  · obtain ⟨z,hz,hi⟩ := hx
    let U := B ∪ I.image P
    have hu (Q : K[X]) (h : Q ∈ U) : Q.Monic ∧ Irreducible Q := by
      rcases Finset.mem_union.mp h with h|h
      · exact hB _ h
      obtain ⟨i,hh,rfl⟩ := Finset.mem_image.mp h
      exact hp i hh
    have hsub : B ⊆ U := Finset.subset_union_left
    have hl : L ∣ completeModulus K U := modulus_mono K B U hB hsub
    have hne : ¬ P₀ ∣ completeModulus K U := by
      apply (hA _ h₀).2.coprime_iff_not_dvd.mp
      apply IsCoprime.prod_right
      intro Q hQ
      have hnot : P₀ ∉ U := by
        intro h
        rcases Finset.mem_union.mp h with h|h
        · exact hkeep h
        obtain ⟨i,hh,he⟩ := Finset.mem_image.mp h
        exact (hD i hh z (hi i hh)).1 he
      exact completePrimes_pairwise K (insert P₀ U)
        (by intro R h; rcases Finset.mem_insert.mp h with rfl|h
            · exact hA _ h₀
            · exact hu _ h)
        (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hQ) (by rintro rfl; contradiction)
    have he (y : K[X]) : (L ∣ y-a ∧ ∀ i ∈ I, D i y) ↔ completeModulus K U ∣ y-z := by
      rw [modulus_dvd K U hu]
      constructor
      · rintro ⟨ha,h⟩ Q hQ
        rcases Finset.mem_union.mp hQ with hQ|hQ
        · have hl' : L ∣ y-z := by simpa using dvd_sub ha hz
          exact (modulus_dvd K B hB _).mp hl' Q hQ
        obtain ⟨i,hh,rfl⟩ := Finset.mem_image.mp hQ
        exact ((hD i hh z (hi i hh)).2 y).mp (h i hh)
      · intro h
        have hh := dvd_trans hl ((modulus_dvd K U hu _).mpr h)
        exact ⟨by simpa using dvd_add hh hz, fun i hI =>
          ((hD i hI z (hi i hI)).2 y).mpr (h _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hI)))⟩
    simp_rw [he]
    have hm := completeModulus_monic K U hu
    exact slice_piece K n d t _ hb A hA hd r _ z hm (natDegree_le_of_dvd hl hm.ne_zero)
      ⟨P₀,h₀,hne⟩ c hc
  · left
    have he : (residues K t).filter (fun Z => L ∣ Z-a ∧ ∀ i ∈ I, D i Z) = ∅ :=
      Finset.eq_empty_of_forall_notMem fun Z h => hx ⟨Z,(Finset.mem_filter.mp h).2⟩
    rw [he,Finset.sum_empty,abs_zero]
    exact pow_nonneg (zero_le_one.trans (fieldSize_gt_one K).le) _

def excludes {ι : Type*} (I : Finset ι) (D : ι → K[X] → Prop) (Z : K[X]) : ℝ :=
  ∏ i ∈ I, (if D i Z then 0 else 1)

omit [Fintype K] in
theorem exclusion_sum {ι : Type*} (I : Finset ι) (D : ι → K[X] → Prop) (Z : K[X]) :
    excludes K I D Z = ∑ U ∈ I.powerset, if ∀ i ∈ U, D i Z then (-1 : ℝ)^U.card else 0 := by
  have h (i : ι) : (if D i Z then 0 else 1 : ℝ) = 1-(if D i Z then 1 else 0) := by
    split_ifs <;> simp
  unfold excludes
  simp_rw [h]
  rw [Finset.prod_sub]
  apply Finset.sum_congr rfl
  intro U _
  rw [Finset.prod_const_one,mul_one,Finset.prod_boole]
  split_ifs <;> simp

theorem expansion_finset {ι : Type*} (n d t b : ℕ) (hb : b ≤ t/100)
    (F : K[X]) (hF : F ≠ 0) (hdeg : F.natDegree ≤ 4*n)
    (I : Finset ι) (f : ι → ℝ)
    (hc : I.card ≤ Fintype.card K ^ b * (2 ^ (primeDivisors K F).card)^3)
    (h : ∀ i ∈ I, LocalSignPiece K n d t b (f i)) :
    PrimitiveExpansion K n d t (∑ i ∈ I, f i) := by
  let e := I.equivFin.symm
  refine ⟨F,I.card,b,fun j => f (e j),hF,hdeg,hb,hc,?_,fun j => h _ (e j).property⟩
  rw [← I.sum_attach]
  exact (Equiv.sum_comp e (fun i => f i.val)).symm

theorem expansion_of_exclusions {ι : Type*} (n d t : ℕ)
    (F : K[X]) (hF : F ≠ 0) (hdeg : F.natDegree ≤ 4*n)
    (B : Finset K[X]) (hB : ∀ P ∈ B, P.Monic ∧ Irreducible P)
    (hb : (completeModulus K B).natDegree ≤ t/100)
    (A : Finset K[X]) (hA : ∀ P ∈ A, P.Monic ∧ Irreducible P)
    (hd : (completeModulus K A).natDegree ≤ 2*n+2*(d/100))
    (r : K[X] → K[X]) (P₀ : K[X]) (h₀ : P₀ ∈ A) (hkeep : P₀ ∉ B)
    (I : Finset ι) (P : ι → K[X]) (D : ι → K[X] → Prop)
    (hI : I.card ≤ (primeDivisors K F).card*3)
    (hp : ∀ i ∈ I, (P i).Monic ∧ Irreducible (P i))
    (hD : ∀ i ∈ I, ∀ z, D i z → P i ≠ P₀ ∧ ∀ y, D i y ↔ P i ∣ y-z)
    (W : K[X] → ℝ) (hw : ∀ a, |W a| ≤ 1)
    (hper : ∀ z a, completeModulus K B ∣ z-a → W z = W a) :
    PrimitiveExpansion K n d t
      (∑ Z ∈ residues K t, W Z * signProduct K A r Z * excludes K I D Z) := by
  let L := completeModulus K B
  let J := residues K L.natDegree ×ˢ I.powerset
  let f := fun i : K[X] × Finset ι =>
    ∑ Z ∈ (residues K t).filter (fun Z => L ∣ Z-i.1 ∧ ∀ j ∈ i.2, D j Z),
      (W i.1 * (-1 : ℝ)^i.2.card) * signProduct K A r Z
  have hm := completeModulus_monic K B hB
  have he : ∑ i ∈ J, f i = ∑ Z ∈ residues K t, W Z * signProduct K A r Z * excludes K I D Z := by
    unfold f
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro Z _
    rw [Finset.sum_product]
    rw [Finset.sum_eq_single_of_mem (Z %ₘ L) (residue_remainder_mem K L Z hm)]
    · have hz := remainder_congr K L Z hm
      rw [exclusion_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro U _
      simp only [hz,true_and,hper Z _ hz,mul_ite,mul_zero]
      split_ifs <;> ring
    · intro a ha hne
      have hnd : ¬ L ∣ Z-a := fun h => hne (residue_remainder_unique K L Z a hm ha h).symm
      simp [hnd]
  rw [← he]
  apply expansion_finset K n d t _ hb F hF hdeg J f
  · rw [Finset.card_product,residues_card,Finset.card_powerset,← pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hI)
  · rintro ⟨a,U⟩ h
    have hu := Finset.mem_powerset.mp (Finset.mem_product.mp h).2
    exact congruence_piece K n d t B hB hb A hA hd r P₀ h₀ hkeep U P D
      (fun i hi => hp i (hu hi)) (fun i hi => hD i (hu hi)) a _
      (by simpa [abs_mul,abs_pow] using hw a)

#print axioms modulus_mono
#print axioms congruence_piece
#print axioms exclusion_sum
#print axioms expansion_finset
#print axioms expansion_of_exclusions
end
end TwinGoldFqt
