import TwinGoldFqt.AveragedAssembly

/-! An intersection of prescribed residues is either empty or a single
congruence. Evaluate the signs fixed by the modulus before shortening the box. -/
namespace TwinGoldFqt
noncomputable section
open Polynomial
open scoped Classical
variable (K : Type*) [Field K] [Fintype K]

def LocalSignPiece (n d t b : ℕ) (x : ℝ) : Prop :=
  |x| ≤ fieldSize K ^ (t-b-t/100) ∨
  ∃ (S : Finset K[X]) (u v : K[X] → K[X]) (w : ℕ) (c : ℝ),
    (∀ P ∈ S, P.Monic ∧ Irreducible P) ∧ S.Nonempty ∧
    (completeModulus K S).natDegree ≤ 2*n+2*(d/100) ∧
    (∀ P ∈ S, IsCoprime (u P) P) ∧ |c| ≤ 1 ∧ w ≤ t-b ∧ t-b ≤ w+t/100 ∧
    x = c * (↑(∑ J ∈ residues K w, ∏ P ∈ S, normLocalCharacter K P (v P + u P*J)) : ℝ)

def PrimitiveExpansion (n d t : ℕ) (x : ℝ) : Prop :=
  ∃ (F : K[X]) (M b : ℕ) (f : Fin M → ℝ),
    F ≠ 0 ∧ F.natDegree ≤ 4*n ∧ b ≤ t/100 ∧
    M ≤ Fintype.card K ^ b * (2 ^ (primeDivisors K F).card)^3 ∧
    x = ∑ i, f i ∧ ∀ i, LocalSignPiece K n d t b (f i)

def signProduct (S : Finset K[X]) (r : K[X] → K[X]) (Z : K[X]) : ℝ :=
  ∏ P ∈ S, (normLocalCharacter K P (Z-r P) : ℝ)

theorem sign_abs (P Z : K[X]) : |(normLocalCharacter K P Z : ℝ)| ≤ 1 := by
  unfold normLocalCharacter
  split_ifs with h
  · let : Fact P.Monic := ⟨h.1⟩
    let : Fact (Irreducible P) := ⟨h.2⟩
    let : Fintype (AdjoinRoot P) := quotientFintype K P h.1
    exact_mod_cast quadratic_abs_le_one (AdjoinRoot P) (AdjoinRoot.mk P Z)
  · norm_num

theorem signProduct_abs (S : Finset K[X]) (r : K[X] → K[X]) (Z : K[X]) :
    |signProduct K S r Z| ≤ 1 := by
  rw [signProduct,Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => sign_abs K _ _)

theorem sign_congr_dvd (P f g : K[X]) (h : P ∣ f-g) :
    normLocalCharacter K P f = normLocalCharacter K P g := by
  have he := (residue_eq_zero_iff K P _).mpr h
  rw [map_sub,sub_eq_zero] at he
  unfold normLocalCharacter
  split_ifs <;> simp only [he]

theorem modulus_dvd (S : Finset K[X]) (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    (f : K[X]) : completeModulus K S ∣ f ↔ ∀ P ∈ S, P ∣ f := by
  constructor
  · exact fun h P hP => dvd_trans (Finset.dvd_prod_of_mem (fun R => R) hP) h
  · exact Finset.prod_dvd_of_coprime (s := id) (completePrimes_pairwise K S hS)

theorem slice_reindex (M a : K[X]) (hm : M.Monic) (t : ℕ) (ht : M.natDegree ≤ t)
    (f : K[X] → ℝ) :
    (∑ Z ∈ (residues K t).filter (fun Z => M ∣ Z-a), f Z) =
      ∑ J ∈ residues K (t-M.natDegree), f (a %ₘ M+M*J) := by
  let u := a %ₘ M
  have hu := residue_inclusion K _ t u ht (residue_remainder_mem K M a hm)
  have hd := remainder_congr K M a hm
  have he (J : K[X]) : M*J ∈ residues K t ↔ J ∈ residues K (t-M.natDegree) := by
    simpa only [Nat.add_sub_of_le ht] using residue_mul_iff K M J hm (t-M.natDegree)
  symm
  apply Finset.sum_bij (fun J _ => u+M*J)
  · intro J hJ
    refine Finset.mem_filter.mpr ⟨residues_add K _ _ _ hu ((he J).mpr hJ),?_⟩
    convert dvd_sub (dvd_mul_right M J) hd using 1
    unfold u; ring
  · exact fun _ _ _ _ h => mul_left_cancel₀ hm.ne_zero (add_left_cancel h)
  · intro Z hZ
    obtain ⟨hz,hz'⟩ := Finset.mem_filter.mp hZ
    have h : M ∣ Z-u := by simpa only [sub_add_sub_cancel] using dvd_add hz' hd
    obtain ⟨J,hJ⟩ := h
    refine ⟨J,(he J).mp ?_,by rw [← hJ]; ring⟩
    rw [← hJ]
    exact residues_sub K _ _ _ hz hu
  · intros; rfl

theorem slice_piece (n d t b : ℕ) (_hb : b ≤ t/100)
    (S : Finset K[X]) (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    (hdeg : (completeModulus K S).natDegree ≤ 2*n+2*(d/100))
    (r : K[X] → K[X]) (M a : K[X]) (hm : M.Monic) (hd : b ≤ M.natDegree)
    (hkeep : ∃ P ∈ S, ¬ P ∣ M)
    (c : ℝ) (hc : |c| ≤ 1) :
    LocalSignPiece K n d t b
      (∑ Z ∈ (residues K t).filter (fun Z => M ∣ Z-a), c * signProduct K S r Z) := by
  have hbound (Z : K[X]) : |c * signProduct K S r Z| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans (signProduct_abs K S r Z)
  have hq := fieldSize_gt_one K
  have hq0 := lt_trans zero_lt_one hq
  rcases le_or_gt t M.natDegree with ht|ht
  · left
    have h := slice_small K M a hm t ht (fun Z => c*signProduct K S r Z) hbound
    rw [lowMean,← Finset.sum_filter,abs_div,abs_of_pos (pow_pos hq0 t),div_pow,one_pow] at h
    exact ((div_le_div_iff_of_pos_right (pow_pos hq0 t)).mp h).trans (one_le_pow₀ hq.le)
  rw [slice_reindex K M a hm t ht.le]
  by_cases hlarge : b+t/100 ≤ M.natDegree
  · left
    apply (sum_bound_card _ _ 1 (fun _ _ => hbound _)).trans
    rw [mul_one,residues_card,Nat.cast_pow]
    exact pow_le_pow_right₀ hq.le (by omega)
  let A := S.filter (fun P => ¬ P ∣ M)
  let B := S.filter (fun P => P ∣ M)
  have hsub : A ⊆ S := Finset.filter_subset _ _
  have hB (P : K[X]) (hP : P ∈ B) := (Finset.mem_filter.mp hP).2
  have hM := (completeModulus_monic K S hS).ne_zero
  have hA : (completeModulus K A).natDegree ≤ (completeModulus K S).natDegree :=
    natDegree_le_of_dvd ((modulus_dvd K A (fun Q h => hS _ (hsub h)) _).mpr (fun _ h => Finset.dvd_prod_of_mem (fun Q => Q) (hsub h))) hM
  obtain ⟨P,hP,hnd⟩ := hkeep
  let u := a %ₘ M
  refine Or.inr ⟨A,fun _ => M,fun Q => u-r Q,t-M.natDegree,c*signProduct K B r u,
    fun Q hQ => hS _ (hsub hQ),⟨P,Finset.mem_filter.mpr ⟨hP,hnd⟩⟩,hA.trans hdeg,
    fun Q hQ => ((hS Q (hsub hQ)).2.coprime_iff_not_dvd.mpr
      (Finset.mem_filter.mp hQ).2).symm,?_,by omega,by omega,?_⟩
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans (signProduct_abs K B r u)
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro J _
  unfold signProduct
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun Q => Q ∣ M),mul_assoc]
  congr 1
  apply congrArg₂ (· * ·)
  · apply Finset.prod_congr rfl
    intro Q hQ
    congr 1
    apply sign_congr_dvd
    convert dvd_mul_of_dvd_left (hB Q hQ) J using 1
    unfold u; ring
  · apply Finset.prod_congr rfl
    intro Q hQ
    rw [show a %ₘ M + M*J-r Q = u-r Q+M*J by unfold u; ring]

#print axioms sign_abs
#print axioms signProduct_abs
#print axioms sign_congr_dvd
#print axioms modulus_dvd
#print axioms slice_reindex
#print axioms slice_piece
end
end TwinGoldFqt
