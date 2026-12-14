import TwinGoldFqt.GoldbachIntegration
import TwinGoldFqt.GateDeletion
import TwinGoldFqt.ProgressionRange

/-! An alternative **conditional** route. It needs two inequalities,
with no trace packets supplied by the caller. The progression saving is
existential, so this route does not recover the specific δ of Proposition 1. -/
namespace TwinGoldFqt
noncomputable section
variable (K : Type*) [Field K] [Fintype K] [DecidableEq K]

/-- Equation (6) only for the two families used by the assembly.
In the reflected case the CRT coefficient is the negative of the
monic divisor in longEligiblePairs. -/
def LongCharacterComparison (p : ℕ) [CharP K p] (hp : p.Prime) : Prop :=
  ∀ n j l, (j,l) ∈ longDegreeIndices n →
    ∀ T B Q r : Polynomial K,
    ((admissible K n T ∧ (B,Q) ∈ longEligiblePairs K n j (longSmallDegree n l) T) ∨
     (0 < n ∧ (∃ h ∈ residues K n, T = goldbachTarget K n h) ∧
        (-B,Q) ∈ longEligiblePairs K n j (longSmallDegree n l) T)) →
    r ∈ derivativeValues K (j-longSmallDegree n l) →
    longD1 K T B Q r ≠ 0 → longD2 K n l T B Q r ≠ 0 →
    let t := fiberDim p (j-longSmallDegree n l)
    1 < t → t < (completeModulus K (longPrimeSet K n l T B Q r)).natDegree →
    |longRestrictedCharacterMean K p n j l hp T B Q r -
      longCompleteCharacterMean K p n j l hp T B Q r| ≤
      2 * binomialTail (longPunctureCount K n l T B Q r) t (1/Real.sqrt (fieldSize K))

theorem geometry_inputs_of_comparison (p : ℕ) [CharP K p] (hp : p.Prime)
    (H : LongCharacterComparison K p hp) :
    RegularLongCharacterGeometryInput K p hp ∧ GoldbachCharacterGeometryInput K p hp := by
  constructor
  · intro n h hh j l hjl B Q hbq r hr hz1 hz2
    exact character_geometry_of_comparison K p n j l hp h B Q r
      (H n j l hjl h B Q r (.inl ⟨hh,hbq⟩) hr hz1 hz2)
  · intro n h hn hh j l hjl B Q hbq r hr hz1 hz2
    exact character_geometry_of_comparison K p n j l hp (goldbachTarget K n h) (-B) Q r
      (H n j l hjl _ (-B) Q r (.inr ⟨hn,⟨h,hh,rfl⟩,by simpa only [neg_neg] using hbq⟩)
        hr hz1 hz2)

theorem twin_and_goldbach_of_estimates (p : ℕ) [CharP K p]
    (hfield : FieldSizeHypothesis K p)
    (Hshort : ∃ δ C : ℝ, ∃ d₀ : ℕ, 0 < δ ∧ 0 ≤ C ∧ EventualProgressionEstimate K δ C d₀)
    (Hlong : LongCharacterComparison K p hfield.1) :
    TheoremOne K ∧ (∃ c : ℝ, 0 < c ∧ PrimePairAsymptotic K c) ∧
      (∃ c : ℝ, 0 < c ∧ GoldbachAsymptotic K c) := by
  obtain ⟨δ,C,d₀,hδ,hC,H⟩ := Hshort
  obtain ⟨delta,hd,hd',hs⟩ := short_of_eventual_progression K δ C d₀ hδ hC H
  obtain ⟨ht,hg⟩ := geometry_inputs_of_comparison K p hfield.1 Hlong
  have hp : 3 ≤ p := by
    have hp2 := hfield.1.two_le
    obtain ⟨k,hk⟩ := hfield.2.1
    omega
  have hB := paper_base_large p hp
  have hq' : paperBase p ^ 2 < fieldSize K := hfield.2.2
  have hq4 : 4 ≤ fieldSize K := by nlinarith only [hq', hB, sq_nonneg (paperBase p - 4096)]
  have h2 := odd_field_two_ne_zero K p hp
  have h2poly : (2 : Polynomial K) ≠ 0 := by
    intro hz
    apply h2
    simpa using congrArg (Polynomial.eval (0 : K)) hz
  obtain ⟨hdlong,hgl⟩ := goldbach_long_of_character_geometry K p hfield hg
  have hgold := goldbach_asymptotic_from_short_and_long K _ _ hd hd' hdlong hq4 h2 h2poly hs hgl
  have Htrace := regularLongTrace_of_character_geometry K p hfield.1 (by omega) ht
  have Hactual := actualLongInput_of_regular_traces K p hfield.1 (by omega) (by linarith) Htrace
  obtain ⟨hc1,hlong⟩ := proposition_two_conditional K p hfield
    (longExpansion_of_actual_input K p hp Hactual)
  let c1 := longSaving (fieldSize K) p
  have hc1' : 0 < c1 := hc1
  let c : ℝ := min (delta/6) (min (c1/2) (1/16))
  have hcpos : 0 < c := by dsimp [c]; exact lt_min (by linarith) (lt_min (by linarith) (by norm_num))
  have hcs : c ≤ delta/6 := min_le_left _ _
  have hcl : c ≤ c1/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hce : c ≤ 1/16 := (min_le_right _ _).trans (min_le_right _ _)
  have hshort := uniform_weaken K _ c (delta/6) hcs
    (short_uniform_of_progression K delta hd hd' hs)
  have hlong' := long_uniform_of_estimate K c c1 (fieldSize_gt_one K) (by linarith) hlong
  have he := uniform_weaken K _ c (1/16) hce
    (euler_uniform_of_coefficients K (eulerCoefficientInput_proved K hq4))
  have hcorr := assemble K c (correlation_split K) hshort hlong' he
  refine ⟨⟨c,hcpos,hcorr⟩,⟨c,hcpos,?_⟩,hgold⟩
  exact unweight_pair_count K c (weighted_pair_count_of_inputs K c hcorr
    (prime_power_uniform K c (by linarith)))

/-- Only odd translated characters remain. The uniform comparison must
hold after affine substitution, including restriction to a residue class. -/
def OddCharacterComparison (p : ℕ) [CharP K p] (hp : p.Prime) : Prop :=
  ∀ n j l, (j,l) ∈ longDegreeIndices n →
    ∀ T B Q r : Polynomial K,
    ((admissible K n T ∧ (B,Q) ∈ longEligiblePairs K n j (longSmallDegree n l) T) ∨
     (0 < n ∧ (∃ h ∈ residues K n, T = goldbachTarget K n h) ∧
        (-B,Q) ∈ longEligiblePairs K n j (longSmallDegree n l) T)) →
    r ∈ derivativeValues K (j-longSmallDegree n l) →
    longD1 K T B Q r ≠ 0 → longD2 K n l T B Q r ≠ 0 →
    let t := fiberDim p (j-longSmallDegree n l)
    1 < t → t < (completeModulus K (longPrimeSet K n l T B Q r)).natDegree →
    let R := longOddPart K p n j l hp T B Q r
    InteriorComparison K R.1 R.2

theorem long_comparison_of_odd (p : ℕ) [CharP K p] (hp : p.Prime)
    (h2 : (2 : K) ≠ 0) (H : OddCharacterComparison K p hp) :
    LongCharacterComparison K p hp := by
  intro n j l hjl T B Q r hc hr hd he
  dsimp only
  intro ht hb
  have hT : T ≠ 0 := by
    rcases hc with h|h
    · exact h.1.1
    · obtain ⟨_,⟨h,hh,rfl⟩,_⟩ := h
      exact (goldbach_target_properties K n h hh h2).1
  exact long_difference_of_odd_part K p n j l hp T B Q r hT hd he
    (H n j l hjl T B Q r hc hr hd he ht hb) (lt_trans Nat.zero_lt_one ht)

theorem twin_and_goldbach_of_external_and_odd (p : ℕ) [CharP K p]
    (hfield : FieldSizeHypothesis K p)
    (Hshort : ExternalProgressionSaving K (1/50))
    (Hlong : OddCharacterComparison K p hfield.1) :
    TheoremOne K ∧ (∃ c : ℝ, 0 < c ∧ PrimePairAsymptotic K c) ∧
      (∃ c : ℝ, 0 < c ∧ GoldbachAsymptotic K c) := by
  have hp : 3 ≤ p := by
    have hp2 := hfield.1.two_le
    obtain ⟨k,hk⟩ := hfield.2.1
    omega
  exact twin_and_goldbach_of_estimates K p hfield (eventual_progression_of_external K Hshort)
    (long_comparison_of_odd K p hfield.1 (odd_field_two_ne_zero K p hp) Hlong)

#print axioms long_comparison_of_odd
#print axioms twin_and_goldbach_of_external_and_odd
#print axioms geometry_inputs_of_comparison
#print axioms twin_and_goldbach_of_estimates
end
end TwinGoldFqt
