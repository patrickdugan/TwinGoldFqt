import TwinGoldFqt.FiberSpecialization
import TwinGoldFqt.MeanTail

/-! Lemma 3 in the surjective evaluation range, and reduction outside it
to the numerical inequality (6). No cohomology is postulated. -/
namespace TwinGoldFqt
noncomputable section
attribute [local instance] Classical.propDecidable
variable (K : Type*) [Field K] [Fintype K]

/-- Averaging over all translations by the quotient proves uniformity
without counting individual fibers. This includes the modulus 1. -/
theorem residue_quotient_average (m : Polynomial K) (hm : m.Monic)
    (t : ℕ) (ht : m.natDegree ≤ t) (F : AdjoinRoot m → ℝ) :
    letI := quotientFintype K m hm
    (∑ z ∈ residues K t, F (AdjoinRoot.mk m z)) / fieldSize K ^ t =
      (∑ x : AdjoinRoot m, F x) / (Fintype.card (AdjoinRoot m) : ℝ) := by
  classical
  letI := quotientFintype K m hm
  let S := residues K t
  let L := AdjoinRoot.mk m
  have htr (x : AdjoinRoot m) :
      (∑ z ∈ S, F (L z + x)) = ∑ z ∈ S, F (L z) := by
    obtain ⟨f,rfl⟩ := AdjoinRoot.mk_surjective x
    let a := f %ₘ m
    have ha : a ∈ S := by
      apply (mem_residues_iff K t _).mpr
      intro i hi
      exact (mem_residues_iff K _ _).mp (residue_remainder_mem K m f hm) i (ht.trans hi)
    have he : L f = L a := AdjoinRoot.mk_eq_mk.mpr (remainder_congr K m f hm)
    apply Finset.sum_bij (fun z _ => z+a)
    · intro z hz
      exact residues_add K t z a hz ha
    · intro z _ w _ h
      exact add_right_cancel h
    · intro w hw
      exact ⟨w-a,residues_sub K t w a hw ha,sub_add_cancel w a⟩
    · intro z _
      change F (L z + L f) = F (L (z+a))
      rw [he,map_add]
  have hx (z : Polynomial K) : (∑ x : AdjoinRoot m, F (L z + x)) = ∑ x, F x :=
    Equiv.sum_comp (Equiv.addLeft (L z)) F
  have hc : (S.card : ℝ) = fieldSize K ^ t := by
    simp only [S,residues_card,Nat.cast_pow,fieldSize]
  have hq : 0 < fieldSize K := lt_trans zero_lt_one (fieldSize_gt_one K)
  have hcard : 0 < (Fintype.card (AdjoinRoot m) : ℝ) := by exact_mod_cast Fintype.card_pos
  apply (div_eq_div_iff (pow_pos hq t).ne' hcard.ne').mpr
  calc
    _ = ∑ x : AdjoinRoot m, ∑ z ∈ S, F (L z + x) := by
      simp only [htr,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      exact mul_comm _ _
    _ = ∑ z ∈ S, ∑ x : AdjoinRoot m, F (L z + x) := Finset.sum_comm
    _ = _ := by
      simp only [hx,Finset.sum_const,nsmul_eq_mul,hc]
      exact mul_comm _ _

variable [DecidableEq K]

theorem character_means_equal_of_degree (p n j l : ℕ) [CharP K p] (hp : p.Prime)
    (h B Q r : Polynomial K)
    (ht : (completeModulus K (longPrimeSet K n l h B Q r)).natDegree ≤
      fiberDim p (j-longSmallDegree n l)) :
    longRestrictedCharacterMean K p n j l hp h B Q r =
      longCompleteCharacterMean K p n j l hp h B Q r := by
  classical
  let S := longPrimeSet K n l h B Q r
  have hs := longPrimeSet_good K n l h B Q r
  let m := completeModulus K S
  let F : AdjoinRoot m → ℝ := fun x => ∏ P : ↥S,
    longLocalResidueFunction K p n j l hp h B Q r P (completeCRT K S hs x P)
  unfold longRestrictedCharacterMean
  simp_rw [long_character_weight_CRT K p n j l hp h B Q r]
  exact residue_quotient_average K m (completeModulus_monic K S hs) _ ht F

theorem restricted_character_abs (p n j l : ℕ) [CharP K p] (hp : p.Prime)
    (h B Q r : Polynomial K) :
    |longRestrictedCharacterMean K p n j l hp h B Q r| ≤ 1 := by
  classical
  let d := fiberDim p (j-longSmallDegree n l)
  let S := longPrimeSet K n l h B Q r
  have hw (Z : Polynomial K) : |longFiberLocalWeight K p n j l hp h B Q r Z| ≤ 1 := by
    unfold longFiberLocalWeight
    rw [Finset.abs_prod]
    apply Finset.prod_le_one₀ (fun _ _ => abs_nonneg _)
    intro P hP
    have hgood := longPrimeSet_good K n l h B Q r P hP
    letI : Fact P.Monic := ⟨hgood.1⟩
    letI : Fact (Irreducible P) := ⟨hgood.2⟩
    letI : Fintype (AdjoinRoot P) := quotientFintype K P hgood.1
    letI : DecidableEq (AdjoinRoot P) := Classical.decEq _
    unfold fiberLocalAt
    rw [dif_pos hgood]
    rw [← Int.cast_abs]
    exact_mod_cast localWeight_abs (AdjoinRoot P) _ _ _ _ _ _
  have hq : 0 < fieldSize K := lt_trans zero_lt_one (fieldSize_gt_one K)
  unfold longRestrictedCharacterMean
  rw [abs_div,abs_of_pos (pow_pos hq d)]
  apply (div_le_iff₀ (pow_pos hq d)).mpr
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _Z ∈ residues K d, (1 : ℝ) := Finset.sum_le_sum (fun Z _ => hw Z)
    _ = _ := by simp [residues_card,fieldSize]

theorem complete_character_abs (p n j l : ℕ) [CharP K p] (hp : p.Prime)
    (h B Q r : Polynomial K) :
    |longCompleteCharacterMean K p n j l hp h B Q r| ≤ 1 := by
  rw [long_complete_character_mean]
  unfold actualCompleteProduct
  rw [Finset.abs_prod]
  apply Finset.prod_le_one₀ (fun _ _ => abs_nonneg _)
  intro P _
  exact completeMeanAt_abs K _ _ _ _ _ _ _ _ _ p hp

/-- The trace record has purely numerical fields. A direct proof of (6)
suffices. These arrays need not be cohomological traces. Put the midpoint
in degree zero and split the discrepancy in proportion to the tail. -/
theorem comparison_arrays (M t : ℕ) (x A B : ℝ) (hx : 0 ≤ x)
    (ha : |A| ≤ 1) (hb : |B| ≤ 1)
    (h : 1 < t → |A-B| ≤ 2 * binomialTail M t x) :
    ∃ a b : ℕ → ℝ,
      (∀ i ∈ Finset.range (M+1), i < t-1 → a i = b i) ∧
      (∀ i ∈ Finset.range (M+1), |a i| ≤ (M.choose i : ℝ)*x^i) ∧
      (∀ i ∈ Finset.range (M+1), |b i| ≤ (M.choose i : ℝ)*x^i) ∧
      (Finset.range (M+1)).sum a = A ∧ (Finset.range (M+1)).sum b = B := by
  let single := fun (y : ℝ) (i : ℕ) => if i = 0 then y else 0
  have hsingle (y : ℝ) : (Finset.range (M+1)).sum (single y) = y := by
    simp [single]
  by_cases ht : 1 < t
  · let w := fun i : ℕ => if t-1 ≤ i then (M.choose i : ℝ)*x^i else 0
    let L := binomialTail M t x
    have hw : (Finset.range (M+1)).sum w = L := by
      unfold L binomialTail
      rw [Finset.sum_filter]
    have hl : |A-B| ≤ 2*L := h ht
    let c := (A+B)/2
    let k := (A-B)/(2*L)
    have hc : |c| ≤ 1 := by
      dsimp [c]
      rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      linarith [abs_add_le A B]
    have hk : |k| ≤ 1 ∧ k*L = (A-B)/2 := by
      by_cases hz : L = 0
      · have he : A-B = 0 := abs_eq_zero.mp (le_antisymm (by linarith) (abs_nonneg _))
        simp [k,hz,he]
      · have hpos : 0 < L := lt_of_le_of_ne (by linarith [abs_nonneg (A-B)]) (Ne.symm hz)
        dsimp [k]
        constructor
        · rw [abs_div,abs_of_pos (by positivity : 0 < 2*L)]
          exact (div_le_iff₀ (by positivity : 0 < 2*L)).mpr (by linarith)
        · field_simp <;> ring
    let f := fun (s : ℝ) (i : ℕ) => single c i + s*w i
    have hf (s : ℝ) (hs : |s| ≤ 1) (i : ℕ) :
        |f s i| ≤ (M.choose i : ℝ)*x^i := by
      by_cases hi : i = 0
      · subst i
        have hzero : w 0 = 0 := if_neg (by omega)
        simpa [f,single,hzero] using hc
      · simp only [f,single,if_neg hi,zero_add,abs_mul]
        unfold w
        split_ifs
        · rw [abs_of_nonneg (by positivity : 0 ≤ (M.choose i : ℝ)*x^i)]
          exact (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ (M.choose i : ℝ)*x^i)).trans_eq (one_mul _)
        · rw [abs_zero,mul_zero]
          positivity
    have hsum (s : ℝ) : (Finset.range (M+1)).sum (f s) = c+s*L := by
      unfold f
      rw [Finset.sum_add_distrib,← Finset.mul_sum,hsingle,hw]
    refine ⟨f k,f (-k),?_,fun i _ => hf k hk.1 i,
      fun i _ => hf (-k) (by simpa using hk.1) i,?_,?_⟩
    · intro i _ hi
      simp only [f,w,if_neg (not_le.mpr hi),mul_zero]
    · rw [hsum,hk.2]
      dsimp [c]
      ring
    · rw [hsum,neg_mul,hk.2]
      dsimp [c]
      ring
  · refine ⟨single A,single B,fun i _ hi => by omega,?_,?_,hsingle A,hsingle B⟩
    · intro i _
      by_cases hi : i = 0
      · simpa [single,hi] using ha
      · simp only [single,if_neg hi,abs_zero]
        positivity
    · intro i _
      by_cases hi : i = 0
      · simpa [single,hi] using hb
      · simp only [single,if_neg hi,abs_zero]
        positivity

/-- Only the non-surjective cases of (6), with t at least two, need
an additional estimate. Works for either sign of the second coefficient. -/
theorem character_geometry_of_comparison (p n j l : ℕ) [CharP K p] (hp : p.Prime)
    (h B Q r : Polynomial K)
    (H : let t := fiberDim p (j-longSmallDegree n l)
         1 < t → t < (completeModulus K (longPrimeSet K n l h B Q r)).natDegree →
         |longRestrictedCharacterMean K p n j l hp h B Q r -
           longCompleteCharacterMean K p n j l hp h B Q r| ≤
           2 * binomialTail (longPunctureCount K n l h B Q r) t (1/Real.sqrt (fieldSize K))) :
    Nonempty (RegularFiberCharacterGeometry K p n j l hp h B Q r) := by
  let M := longPunctureCount K n l h B Q r
  let t := fiberDim p (j-longSmallDegree n l)
  have hx : 0 ≤ 1/Real.sqrt (fieldSize K) := by positivity
  have hc : 1 < t → |longRestrictedCharacterMean K p n j l hp h B Q r -
      longCompleteCharacterMean K p n j l hp h B Q r| ≤
      2 * binomialTail M t (1/Real.sqrt (fieldSize K)) := by
    intro ht
    rcases lt_or_ge t (completeModulus K (longPrimeSet K n l h B Q r)).natDegree with hd | hd
    · exact H ht hd
    · rw [character_means_equal_of_degree K p n j l hp h B Q r hd,sub_self,abs_zero]
      unfold binomialTail
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg (fun i _ => by positivity))
  obtain ⟨a,b,hm,ha,hb,hr,hf⟩ := comparison_arrays M t _ _ _ hx
    (restricted_character_abs K p n j l hp h B Q r)
    (complete_character_abs K p n j l hp h B Q r) hc
  exact ⟨⟨a,b,hm,ha,hb,hr,hf⟩⟩

#print axioms residue_quotient_average
#print axioms character_means_equal_of_degree
#print axioms restricted_character_abs
#print axioms complete_character_abs
#print axioms comparison_arrays
#print axioms character_geometry_of_comparison
end
end TwinGoldFqt
