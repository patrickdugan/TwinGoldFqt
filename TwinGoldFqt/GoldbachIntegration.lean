import TwinGoldFqt.GoldbachFiber

/-! Conditional long-divisor assembly for Goldbach. All trace data here
refer to the two explicitly defined character averages for T and -B. -/
namespace TwinGoldFqt
noncomputable section
attribute [local instance] Classical.propDecidable
variable (K : Type*) [Field K] [Fintype K]

theorem derivativeFiber_member (d : ℕ) (r W : Polynomial K)
    (hw : W ∈ derivativeFiber K d r) : W ∈ monics K d ∧ W.derivative = r := by
  classical
  unfold derivativeFiber at hw
  exact Finset.mem_filter.mp hw

variable [DecidableEq K]

def GoldbachCharacterGeometryInput (p : ℕ) [CharP K p] (hp : p.Prime) : Prop :=
  ∀ n h, 0 < n → h ∈ residues K n →
    ∀ j l, (j,l) ∈ longDegreeIndices n →
    ∀ B Q, (B,Q) ∈ longEligiblePairs K n j (longSmallDegree n l) (goldbachTarget K n h) →
    ∀ r ∈ derivativeValues K (j-longSmallDegree n l),
    longD1 K (goldbachTarget K n h) (-B) Q r ≠ 0 →
    longD2 K n l (goldbachTarget K n h) (-B) Q r ≠ 0 →
    Nonempty (RegularFiberCharacterGeometry K p n j l hp (goldbachTarget K n h) (-B) Q r)

def goldbach_regular_trace
    (p n j l : ℕ) [CharP K p] (hp : p.Prime) (hodd : p ≠ 2)
    (h B Q r : Polynomial K)
    (hh : h ∈ residues K n) (h2 : (2 : K) ≠ 0) (hjl : (j,l) ∈ longDegreeIndices n)
    (hbq : (B,Q) ∈ longEligiblePairs K n j (longSmallDegree n l) (goldbachTarget K n h))
    (hr : r ∈ derivativeValues K (j-longSmallDegree n l))
    (hz1 : longD1 K (goldbachTarget K n h) (-B) Q r ≠ 0)
    (hz2 : longD2 K n l (goldbachTarget K n h) (-B) Q r ≠ 0)
    (T : RegularFiberCharacterGeometry K p n j l hp (goldbachTarget K n h) (-B) Q r) :
    RegularFiberTrace K p n j l hp (goldbachTarget K n h) (-B) Q r := by
  let c := goldbachFiberScalar K n j l (goldbachTarget K n h) B Q r
  have hc : |c| ≤ 1 := goldbachFiberScalar_abs K n j l (goldbachTarget K n h) B Q r
  refine ⟨fun i => c*T.a i,fun i => c*T.b i,c,hc,?_,?_,?_,?_,?_⟩
  · intro i hi hlow
    exact congrArg (fun x : ℝ => c*x) (T.matchLow i hi hlow)
  · intro i hi
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hc (abs_nonneg _)).trans
      (by simpa only [one_mul] using T.weightA i hi)
  · intro i hi
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hc (abs_nonneg _)).trans
      (by simpa only [one_mul] using T.weightB i hi)
  · rw [← Finset.mul_sum,T.fullTrace,long_complete_character_mean]
  · rw [← Finset.mul_sum,T.restrictedTrace]
    rw [← goldbach_weight_reflection K n l h B Q]
    exact (goldbach_fiber_normalized K p n j l hp hodd h B Q r hh h2 hjl hbq hr hz1 hz2).symm

def GoldbachFiberInput (p : ℕ) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ n h, 0 < n → h ∈ residues K n →
    ∀ j l, (j,l) ∈ longDegreeIndices n →
    ∀ bq ∈ longEligiblePairs K n j (longSmallDegree n l) (goldbachTarget K n h),
      Nonempty (ActualLongFiberData K p n (j-longSmallDegree n l) A
        (goldbachAffineWeight K n l h bq.1 bq.2))

theorem goldbach_fiber_input (p : ℕ) [CharP K p] (hp : p.Prime)
    (hodd : p ≠ 2) (hq : 2 ≤ fieldSize K) (h2 : (2 : K) ≠ 0)
    (H : GoldbachCharacterGeometryInput K p hp) : GoldbachFiberInput K p := by
  classical
  obtain ⟨A,hA,hbins⟩ := reflectedLabel_uniform K hq
  refine ⟨A,hA,?_⟩
  intro n h hn hh j l hjl bq hbq
  let T := goldbachTarget K n h
  have ht := goldbach_target_properties K n h hh h2
  let B := bq.1
  let Q := bq.2
  have hbq' : (B,Q) ∈ longEligiblePairs K n j (longSmallDegree n l) T := hbq
  let d := j-longSmallDegree n l
  let valid : Polynomial K → Prop := fun r =>
    r ∈ derivativeValues K d ∧ longD1 K T (-B) Q r ≠ 0 ∧ longD2 K n l T (-B) Q r ≠ 0
  let data : (r : Polynomial K) → valid r → RegularFiberTrace K p n j l hp T (-B) Q r :=
    fun r hr => goldbach_regular_trace K p n j l hp hodd h B Q r hh h2 hjl hbq' hr.1 hr.2.1 hr.2.2
      (Classical.choice (H n h hn hh j l hjl B Q hbq' r hr.1 hr.2.1 hr.2.2))
  let a : Polynomial K → ℕ → ℝ := fun r i => if hr : valid r then (data r hr).a i else 0
  let b : Polynomial K → ℕ → ℝ := fun r i => if hr : valid r then (data r hr).b i else 0
  refine ⟨{
    degreeA := longLabel K T (-B) Q
    conductor := longPunctureCount K n l T (-B) Q
    traceA := a
    traceB := b
    degreeBound := fun r hr => reflectedLabel_degree K n j l T B Q r hjl hbq' hr
    conductorBound := fun r hr => goldbach_conductor_le K n j l h B Q r hh h2 hjl hbq' hr
    traceMatch := ?_
    weightA := ?_
    weightB := ?_
    localMean := ?_
    degreeCount := fun k _ => hbins n T ht j l hjl B Q hbq' k
    normalized := ?_ }⟩
  · intro r hr i hi hlow
    by_cases hvr : valid r
    · simpa only [a,b,dif_pos hvr] using (data r hvr).matchLow i hi hlow
    · simp [a,b,hvr]
  · intro r hr i hi
    by_cases hvr : valid r
    · simpa only [a,dif_pos hvr] using (data r hvr).weightA i hi
    · simp only [a,dif_neg hvr,abs_zero]
      positivity
  · intro r hr i hi
    by_cases hvr : valid r
    · simpa only [b,dif_pos hvr] using (data r hvr).weightB i hi
    · simp only [b,dif_neg hvr,abs_zero]
      positivity
  · intro r hr
    by_cases hvr : valid r
    · simp only [b,dif_pos hvr]
      rw [(data r hvr).fullTrace,abs_mul]
      calc
        _ ≤ 1*|actualCompleteProduct K p n j l hp T (-B) Q r| :=
          mul_le_mul_of_nonneg_right (data r hvr).scalarBound (abs_nonneg _)
        _ ≤ _ := by
          rw [one_mul]
          exact reflectedCompleteProduct_bound K p n j l hp hodd T B Q r ht.1 hbq' hvr.2.1
    · simp only [b,dif_neg hvr,Finset.sum_const_zero,abs_zero]
      exact qpow_nonneg _ _ (by have := fieldSize_gt_one K; linarith)
  · intro r hr
    by_cases hvr : valid r
    · change (Finset.range (longPunctureCount K n l T (-B) Q r+1)).sum (a r) =
        (derivativeFiber K d r).sum (goldbachAffineWeight K n l h B Q) / fieldSize K^fiberDim p d
      rw [goldbach_weight_reflection]
      simpa only [a,dif_pos hvr] using (data r hvr).restrictedTrace
    · have hz : longD1 K T (-B) Q r = 0 ∨ longD2 K n l T (-B) Q r = 0 := by
        by_contra! hz
        exact hvr ⟨hr,hz.1,hz.2⟩
      have hsum : (derivativeFiber K d r).sum (goldbachAffineWeight K n l h B Q) = 0 := by
        apply Finset.sum_eq_zero
        intro W hW
        obtain ⟨hWm,hWr⟩ := derivativeFiber_member K d r W hW
        exact goldbach_zero_weight K n j l h B Q W r hh hjl hbq' hWm hWr hz
      change (Finset.range (longPunctureCount K n l T (-B) Q r+1)).sum (a r) =
        (derivativeFiber K d r).sum (goldbachAffineWeight K n l h B Q) /
          fieldSize K^fiberDim p d
      simp [a,hvr,hsum]

def GoldbachExpansionInput (p : ℕ) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ n h, 0 < n → h ∈ residues K n →
    ∃ (N : ℕ) (B : Fin N → LongBlock),
      N ≤ 2 * n ^ 2 ∧
      (∀ i, LongBlockValid (fieldSize K) p n A (B i)) ∧
      goldbachLongPart K n h = ∑ i : Fin N, (B i).value (fieldSize K)

theorem goldbach_expansion (p : ℕ) [CharP K p] (hp : 3 ≤ p)
    (H : GoldbachFiberInput K p) : GoldbachExpansionInput K p := by
  classical
  obtain ⟨A,hA,H⟩ := H
  refine ⟨A,hA,?_⟩
  intro n h hn hh
  let I := longDegreeIndices n
  let P := fun jl : ↥I => longEligiblePairs K n jl.val.1
    (longSmallDegree n jl.val.2) (goldbachTarget K n h)
  let D := fun jl : ↥I => jl.val.1-longSmallDegree n jl.val.2
  let F : (jl : ↥I) → ↥(P jl) → LongFiberPacket := fun jl bq =>
    actualLongFiberPacket K p n (D jl) A
      (goldbachAffineWeight K n jl.val.2 h bq.val.1 bq.val.2)
      (Classical.choice (H n h hn hh jl.val.1 jl.val.2 jl.property bq.val bq.property))
  let B : ↥I → LongBlock := fun jl =>
    { d := D jl
      count := (P jl).card
      weight := fun _ => (jl.val.1 : ℝ)*(jl.val.2 : ℝ)
      fibers := fun i => F jl (longEnum (P jl) i) }
  refine ⟨I.card,fun i => B (longEnum I i),longDegreeIndices_card n hn,?_,?_⟩
  · intro i
    let jl := longEnum I i
    have hjl := Finset.mem_product.mp jl.property
    have hj := Finset.mem_filter.mp hjl.1
    have hjn : jl.val.1 ≤ n := by have := Finset.mem_range.mp hj.1; omega
    have hln : jl.val.2 ≤ n := by have := Finset.mem_range.mp hjl.2; omega
    have hk := longSmallDegree_le n jl.val.2 hln
    obtain ⟨hkj,hdlow,hdhigh⟩ := long_case_degree n jl.val.1
      (longSmallDegree n jl.val.2) hjn hj.2 hk
    have hd : 0 < D jl := by dsimp [D]; omega
    refine ⟨hdlow,hdhigh,?_,?_,?_⟩
    · change ((P jl).card : ℝ) ≤ fieldSize K ^ (n-D jl)
      unfold fieldSize
      exact_mod_cast longEligiblePairs_card K n jl.val.1
        (longSmallDegree n jl.val.2) (goldbachTarget K n h) hjn hkj.le
    · intro _
      exact longDegreeIndices_weight n jl.val.1 jl.val.2 hjn hln
    · intro b
      exact actualLongFiberPacket_valid K p n (D jl) hp hd A _ _
  · rw [goldbachLongPart_actual_fibers K p n h hh]
    symm
    -- Use a total arithmetic summand outside the subtype before
    -- dropping the membership witnesses from the two enumerations.
    let g := fun (jl : ℕ × ℕ) (bq : Polynomial K × Polynomial K) =>
      fieldSize K ^ fiberDim p (jl.1-longSmallDegree n jl.2) *
        ∑ r ∈ derivativeValues K (jl.1-longSmallDegree n jl.2),
          (derivativeFiber K (jl.1-longSmallDegree n jl.2) r).sum
            (goldbachAffineWeight K n jl.2 h bq.1 bq.2) /
            fieldSize K ^ fiberDim p (jl.1-longSmallDegree n jl.2)
    let G := fun jl : ℕ × ℕ =>
      (jl.1 : ℝ)*(jl.2 : ℝ) *
        (longEligiblePairs K n jl.1 (longSmallDegree n jl.2) (goldbachTarget K n h)).sum (g jl)
    calc
      _ = ∑ i : Fin I.card, G (longEnum I i).val := by
        apply Finset.sum_congr rfl
        intro i _
        let jl := longEnum I i
        change (B jl).value (fieldSize K) = G jl.val
        unfold LongBlock.value
        dsimp only [B,G]
        rw [Finset.mul_sum,← longEnum_sum (P jl)]
        apply Finset.sum_congr rfl
        intro b _
        congr 1
        exact actualLongFiberPacket_value K p n (D jl) A _ _
      _ = I.sum G := longEnum_sum I G
      _ = _ := by
        dsimp [I,longDegreeIndices]
        rw [Finset.sum_product]
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro l _
        dsimp only [G]
        exact congrArg (fun x : ℝ => (j : ℝ)*(l : ℝ)*x)
          (longEligiblePairs_sum K n j (longSmallDegree n l) (goldbachTarget K n h) (fun B Q => g (j,l) (B,Q)))

theorem goldbach_long_of_expansion (p : ℕ) [CharP K p]
    (hfield : FieldSizeHypothesis K p) (H : GoldbachExpansionInput K p) :
    0 < longSaving (fieldSize K) p ∧
      GoldbachLongInput K (longSaving (fieldSize K) p) := by
  let q := fieldSize K
  have hp2 := hfield.1.two_le
  have hp : 3 ≤ p := by
    obtain ⟨k, hk⟩ := hfield.2.1
    omega
  have hq : paperBase p ^ 2 < q := hfield.2.2
  obtain ⟨hq1, _, hc⟩ := long_threshold q p hp hq
  have hq0 : 0 < q := by linarith
  obtain ⟨A, hA, hdata⟩ := H
  obtain ⟨C, hC, hf⟩ := long_fiber_uniform q p hp hq A hA
  refine ⟨hc, 2 * C, by positivity, ?_⟩
  intro n h hn hh
  obtain ⟨N, B, hN, hb, he⟩ := hdata n h hn hh
  let R := (n : ℝ)^2 * C * qpow q ((1-longSaving q p) * (n : ℝ))
  have hR : 0 ≤ R := mul_nonneg (mul_nonneg (sq_nonneg _) hC) (qpow_nonneg q _ hq0.le)
  have hbound : ∀ i, |(B i).value q| ≤ R := by
    intro i
    have hv := hb i
    exact long_block_bound q (longSaving q p) C n (B i) hq0 hC hv.dhigh hv.pairCount
      hv.weightBound (fun j => hf n (B i).d ((B i).fibers j) hv.dlow (hv.valid j))
  rw [he]
  change |∑ i : Fin N, (B i).value q| ≤
    2 * C * (n : ℝ)^4 * qpow q ((1-longSaving q p) * (n : ℝ))
  have hN' : (N : ℝ) ≤ 2 * (n : ℝ)^2 := by exact_mod_cast hN
  calc
    _ ≤ ∑ i : Fin N, |(B i).value q| := by
      simpa only [Real.norm_eq_abs] using norm_sum_le (Finset.univ : Finset (Fin N))
        (fun i => (B i).value q)
    _ ≤ ∑ _i : Fin N, R := Finset.sum_le_sum (fun i _ => hbound i)
    _ = (N : ℝ) * R := by simp [nsmul_eq_mul]
    _ ≤ (2 * (n : ℝ)^2) * R := mul_le_mul_of_nonneg_right hN' hR
    _ = _ := by dsimp [R]; ring

theorem odd_field_two_ne_zero (p : ℕ) [CharP K p] (hp : 3 ≤ p) : (2 : K) ≠ 0 := by
  intro hz
  have hd : p ∣ 2 := (CharP.cast_eq_zero_iff K p 2).mp (by simpa using hz)
  have := Nat.le_of_dvd (by decide : 0 < 2) hd
  omega

theorem goldbach_long_of_character_geometry (p : ℕ) [CharP K p]
    (hfield : FieldSizeHypothesis K p) (H : GoldbachCharacterGeometryInput K p hfield.1) :
    0 < longSaving (fieldSize K) p ∧ GoldbachLongInput K (longSaving (fieldSize K) p) := by
  have hp : 3 ≤ p := by
    have hp2 := hfield.1.two_le
    obtain ⟨k,hk⟩ := hfield.2.1
    omega
  have hq : 2 ≤ fieldSize K := by
    unfold fieldSize
    exact_mod_cast (show 2 ≤ Fintype.card K from Fintype.one_lt_card)
  exact goldbach_long_of_expansion K p hfield (goldbach_expansion K p hp
    (goldbach_fiber_input K p hfield.1 (by omega) hq (odd_field_two_ne_zero K p hp) H))

theorem twin_and_goldbach_of_character_geometry (p : ℕ) [CharP K p]
    (hfield : FieldSizeHypothesis K p)
    (S : ResidueTrace K) (R : RootTraceData K) (U : UnitTraceData K)
    (hbase : ResidueBaseIdentity K S) (hr : RootTraceFormula K S R)
    (hw : RootLowWeights K R) (hh : BoundaryHighComparison K R)
    (hu : UnitTraceFormula K S U) (hc : UnitCoefficientBound K U)
    (hl : LerayMultiplicity K U) (hq : QuadricBettiInput K U)
    (H : RegularLongCharacterGeometryInput K p hfield.1)
    (G : GoldbachCharacterGeometryInput K p hfield.1) :
    TheoremOne K ∧ (∃ c : ℝ, 0 < c ∧ PrimePairAsymptotic K c) ∧
      (∃ c : ℝ, 0 < c ∧ GoldbachAsymptotic K c) := by
  have hp : 3 ≤ p := by
    have hp2 := hfield.1.two_le
    obtain ⟨k,hk⟩ := hfield.2.1
    omega
  obtain ⟨c,hc',ht,hp'⟩ := prime_pairs_from_regular_geometric_traces K p hfield S R U
    hbase hr hw hh hu hc hl hq (regularLongTrace_of_character_geometry K p hfield.1 (by omega) H)
  refine ⟨ht,⟨c,hc',hp'⟩,?_⟩
  obtain ⟨hd,hs⟩ := proposition_one_from_geometric_inputs K p hfield S R U
    hbase hr hw hh hu hc hl hq (meanIdentityInput_proved K)
  obtain ⟨hdlong,hg⟩ := goldbach_long_of_character_geometry K p hfield G
  have hB := paper_base_large p hp
  have hq' : paperBase p ^ 2 < fieldSize K := hfield.2.2
  have hq4 : 4 ≤ fieldSize K := by nlinarith only [hq', hB, sq_nonneg (paperBase p - 4096)]
  have hd' := (paper_delta_properties _ _ hB hq').2.2.1
  have h2 := odd_field_two_ne_zero K p hp
  have h2poly : (2 : Polynomial K) ≠ 0 := by
    intro hz
    apply h2
    simpa using congrArg (Polynomial.eval (0 : K)) hz
  exact goldbach_asymptotic_from_short_and_long K _ _ hd (by linarith) hdlong hq4 h2 h2poly hs hg

#print axioms derivativeFiber_member
#print axioms goldbach_regular_trace
#print axioms goldbach_fiber_input
#print axioms goldbach_expansion
#print axioms goldbach_long_of_expansion
#print axioms odd_field_two_ne_zero
#print axioms goldbach_long_of_character_geometry
#print axioms twin_and_goldbach_of_character_geometry
end
end TwinGoldFqt
