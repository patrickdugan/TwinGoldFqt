import TwinGoldFqt.AveragedSplit

/-! The two exceptional sets in the averaged proof. Counts below are
counts of monic parameters, including the entire derivative kernel. -/
namespace TwinGoldFqt
noncomputable section
attribute [local instance] Classical.propDecidable
variable (K : Type*) [Field K] [Fintype K]

/-- A large squarefree common divisor, with the first slope invertible.
This larger exceptional set also includes primes of the second slope. -/
def largeOverlap (s : ℕ) (A C x y r : Polynomial K) : Prop :=
  ∃ L : Polynomial K, L.Monic ∧ Squarefree L ∧ IsCoprime L A ∧ s ≤ L.natDegree ∧
    L ∣ derivativeNumerator K A x r ∧ L ∣ derivativeNumerator K C y r

theorem overlap_union (p D s : ℕ) [CharP K p] (hp : p.Prime) (hd : 1+s*p < D)
    (Q B u v R a : Polynomial K)
    (hi : Irreducible R) (hc : IsCoprime R (Q*B*(Q*v-B*u))) :
    let E := R^2 * derivativeOffset K (Q*B*R) (Q*v-B*u)
    ((monics K D).filter (fun Y => largeOverlap K s (Q*R) (B*R)
      (u+Q*a) (v+B*a) Y.derivative)).card * Fintype.card K^s ≤
      2^(primeDivisors K E).card * Fintype.card K^D := by
  classical
  let E := R^2 * derivativeOffset K (Q*B*R) (Q*v-B*u)
  have he : E ≠ 0 := auxiliary_cross_ne_zero K Q B _ R hi hc
  let S := (squarefreeDivisors K E).filter (fun L => IsCoprime L (Q*R) ∧ s ≤ L.natDegree)
  let F := fun L => (monics K D).filter
    (fun Y => L ∣ derivativeNumerator K (Q*R) (u+Q*a) Y.derivative)
  have hs : S.card ≤ 2^(primeDivisors K E).card := by
    apply (Finset.card_le_card (Finset.filter_subset _ _)).trans
    rw [squarefree_divisor_image K E he,subsetProducts]
    exact Finset.card_image_le.trans (Finset.card_powerset _).le
  have hu : (monics K D).filter (fun Y => largeOverlap K s (Q*R) (B*R)
      (u+Q*a) (v+B*a) Y.derivative) ⊆ S.biUnion F := by
    intro Y hY
    obtain ⟨hm,L,hl,hf,ha,hdeg,h₁,h₂⟩ := Finset.mem_filter.mp hY
    have hL : L ∣ E := auxiliary_common_dvd K Q B u v R a Y.derivative L h₁ h₂
    exact Finset.mem_biUnion.mpr ⟨L,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨(monicDivisors_mem K E L he).mpr ⟨hl,hL⟩,hf⟩,ha,hdeg⟩,Finset.mem_filter.mpr ⟨hm,h₁⟩⟩
  apply (Nat.mul_le_mul_right _ ((Finset.card_le_card hu).trans Finset.card_biUnion_le)).trans
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ _L ∈ S, Fintype.card K^D := by
      apply Finset.sum_le_sum
      intro L hL
      obtain ⟨hL,ha,hdeg⟩ := Finset.mem_filter.mp hL
      obtain ⟨hm,hf⟩ := Finset.mem_filter.mp hL
      exact derivative_divisor_count K p D s hp _ _ L
        ((monicDivisors_mem K E L he).mp hm).1 hf ha hdeg hd
    _ = S.card * Fintype.card K^D := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hs

/-- Lift any predicate on derivatives to the monic parameters. -/
theorem derivative_select_sum (D : ℕ) (P : Polynomial K → Prop) [DecidablePred P] (w : Polynomial K → ℝ) :
    ∑ Y ∈ (monics K D).filter (fun Y => P Y.derivative), w Y =
    ∑ r ∈ (derivativeValues K D).filter P, (derivativeFiber K D r).sum w := by
  classical
  rw [Finset.sum_filter,derivative_weighted_partition,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro r _
  by_cases h : P r
  · rw [ite_eq_left h]
    apply Finset.sum_congr rfl
    intro Y hY
    rw [(Finset.mem_filter.mp hY).2,ite_eq_left h]
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro Y hY
    rw [(Finset.mem_filter.mp hY).2,ite_eq_right h]

theorem derivative_select_card (p D : ℕ) [CharP K p] (hp : 0 < p)
    (P : Polynomial K → Prop) [DecidablePred P] :
    (((monics K D).filter (fun Y => P Y.derivative)).card : ℝ) =
      ((derivativeValues K D).filter P).card * fieldSize K^fiberDim p D := by
  have h := derivative_select_sum K D P (fun _ => 1)
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at h
  rw [h]
  calc
    _ = ∑ _r ∈ (derivativeValues K D).filter P, fieldSize K ^ fiberDim p D := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [derivative_fiber_card K p D hp r (Finset.mem_filter.mp hr).1,Nat.cast_pow,fieldSize]
    _ = _ := by simp

def BinControl (A : ℝ) : Prop :=
  ∀ (n D i : ℕ) (M H x : Polynomial K), M.Monic → H ≠ 0 →
    M.natDegree ≤ 2*n → H.natDegree ≤ 2*n → x.natDegree ≤ M.natDegree →
    (((derivativeValues K D).filter (fun r => canonicalDegreeLabel K M H x r = i)).card : ℝ) ≤
      A*qpow (fieldSize K) ((D : ℝ)/2 + (1/4800)*(n : ℝ) + (i : ℝ))

theorem small_label_count (p n D s : ℕ) [CharP K p] (hp : 0 < p)
    (hq : 2 ≤ fieldSize K) (M H x : Polynomial K)
    (hm : M.Monic) (hh : H ≠ 0) (hdm : M.natDegree ≤ 2*n) (hdh : H.natDegree ≤ 2*n)
    (hx : x.natDegree ≤ M.natDegree) (A : ℝ) (ha : 0 ≤ A) (hA : BinControl K A) :
    (((monics K D).filter (fun Y => canonicalDegreeLabel K M H x Y.derivative ≤ s)).card : ℝ)
      ≤ A*qpow (fieldSize K) ((D : ℝ)/2 + (n : ℝ)/4800 + 2*s + fiberDim p D) := by
  classical
  let F := canonicalDegreeLabel K M H x
  let S := (derivativeValues K D).filter (fun r => F r ≤ s)
  let B := A*qpow (fieldSize K) ((D : ℝ)/2+(n : ℝ)/4800+s)
  have hB : 0 ≤ B := mul_nonneg ha (qpow_nonneg _ _ (by linarith))
  have hsub : S ⊆ (Finset.range (s+1)).biUnion
      (fun i => (derivativeValues K D).filter (fun r => F r = i)) := by
    intro r hr
    obtain ⟨hr,hi⟩ := Finset.mem_filter.mp hr
    exact Finset.mem_biUnion.mpr ⟨F r,Finset.mem_range.mpr (Nat.lt_succ_of_le hi),
      Finset.mem_filter.mpr ⟨hr,rfl⟩⟩
  have hcount : (S.card : ℝ) ≤ fieldSize K^s * B := by
    calc
      _ ≤ ∑ i ∈ Finset.range (s+1), (((derivativeValues K D).filter
          (fun r => F r = i)).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ Finset.range (s+1), B := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' : (i : ℝ) ≤ s := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hi)
        exact (hA n D i M H x hm hh hdm hdh hx).trans
          (mul_le_mul_of_nonneg_left (qpow_mono _ (by linarith) (by linarith)) ha)
      _ = ((s+1 : ℕ) : ℝ)*B := by simp
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hB
        exact le_trans (show ((s+1 : ℕ) : ℝ) ≤ 2^s by exact_mod_cast Nat.lt_two_pow_self)
          (pow_le_pow_left₀ (by norm_num) hq _)
  have hc : (((monics K D).filter (fun Y => F Y.derivative ≤ s)).card : ℝ) =
      S.card * fieldSize K^fiberDim p D := by
    simpa only [S] using! derivative_select_card K p D hp (fun r => F r ≤ s)
  rw [hc]
  apply (mul_le_mul_of_nonneg_right hcount (pow_nonneg (by linarith : 0 ≤ fieldSize K) _)).trans
  unfold B
  rw [show (D : ℝ)/2 + (n : ℝ)/4800 + 2*s + fiberDim p D =
      (s : ℝ)+((D : ℝ)/2+(n : ℝ)/4800+s)+fiberDim p D by ring,
    qpow_add _ _ (fiberDim p D : ℝ) (by linarith),qpow_add _ (s : ℝ) _ (by linarith),qpow_nat,qpow_nat]
  exact le_of_eq (by ring)

#print axioms overlap_union
#print axioms derivative_select_sum
#print axioms derivative_select_card
#print axioms small_label_count
end
end TwinGoldFqt
