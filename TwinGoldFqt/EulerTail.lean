import TwinGoldFqt.ShortTail
import TwinGoldFqt.PrimePairs

/-! The analytic tail is separated from the Euler-product construction.
The input is a weighted absolute coefficient sum and an exact derivative
identity at z=1, not a bound on shortMain - mainTerm. -/
namespace TwinGoldFqt
noncomputable section
variable (K : Type*) [Field K] [Fintype K]

def eulerCoeff (h : Polynomial K) (j : ℕ) : ℝ :=
  (coprimeMonics K j h).sum (fun C => mobius K C / totient K C)

def eulerDerivativeCoeff (h : Polynomial K) (j : ℕ) : ℝ :=
  (j : ℝ) * eulerCoeff K h j

/-- Explicit outstanding analytic inputs. The quarter-power weight
is weaker than the paper's square-root circle estimate. The constant
is uniform in the shift and its degree. -/
structure EulerCoefficientInput : Prop where
  derivativeSum : ∀ h : Polynomial K, h ≠ 0 →
    HasSum (eulerDerivativeCoeff K h) (-singularSeries K h)
  weightedSummable : ∀ h : Polynomial K, h ≠ 0 →
    Summable (fun j => |eulerDerivativeCoeff K h j| *
      qpow (fieldSize K) ((j : ℝ)/4))
  weightedUniform : ∃ A : ℝ, 0 ≤ A ∧ ∀ n h, admissible K n h →
    (∑' j, |eulerDerivativeCoeff K h j| *
      qpow (fieldSize K) ((j : ℝ)/4)) ≤
        A*qpow (fieldSize K) ((n : ℝ)/32)

/-- Absolute error of a truncated series from a weighted l1 bound. -/
theorem weighted_series_tail (q : ℝ) (hq : 1 < q) (a : ℕ → ℝ)
    (ha : Summable a)
    (hw : Summable (fun j => |a j| * qpow q ((j : ℝ)/4)))
    (k : ℕ) :
    |(∑ j ∈ Finset.range k, a j) - ∑' j, a j| ≤
      qpow q (-(k : ℝ)/4) * ∑' j, |a j| * qpow q ((j : ℝ)/4) := by
  let w : ℕ → ℝ := fun j => |a j| * qpow q ((j : ℝ)/4)
  let b := qpow q (-(k : ℝ)/4)
  have hq0 : 0 < q := by linarith
  have hb : 0 ≤ b := qpow_nonneg q _ hq0.le
  have hw0 : ∀ j, 0 ≤ w j :=
    fun j => mul_nonneg (abs_nonneg _) (qpow_nonneg q _ hq0.le)
  have hshift : Summable (fun j => a (j+k)) :=
    (summable_nat_add_iff k).2 ha
  have hwshift : Summable (fun j => w (j+k)) :=
    (summable_nat_add_iff k).2 hw
  have hsum := ha.sum_add_tsum_nat_add k
  have hwsum := hw.sum_add_tsum_nat_add k
  have hwle : (∑' j, w (j+k)) ≤ ∑' j, w j := by
    change (∑ j ∈ Finset.range k, w j) + (∑' j, w (j+k)) = ∑' j, w j at hwsum
    have hnon : 0 ≤ ∑ j ∈ Finset.range k, w j :=
      Finset.sum_nonneg (fun j _ => hw0 j)
    linarith
  have hpoint : ∀ j, |a (j+k)| ≤ b*w (j+k) := by
    intro j
    have he : b*qpow q (((j+k : ℕ) : ℝ)/4) = qpow q ((j : ℝ)/4) := by
      dsimp [b]
      rw [← qpow_add q _ _ hq0,Nat.cast_add]
      congr 1 <;> ring
    have hone : 1 ≤ qpow q ((j : ℝ)/4) := by
      exact Real.one_le_rpow hq.le (by positivity)
    dsimp only [w]
    calc
      _ = |a (j+k)| * 1 := by ring
      _ ≤ |a (j+k)| * qpow q ((j : ℝ)/4) :=
        mul_le_mul_of_nonneg_left hone (abs_nonneg _)
      _ = _ := by rw [← he]; ring
  have hupper : (∑' j, a (j+k)) ≤ ∑' j, b*w (j+k) :=
    hshift.tsum_le_tsum (fun j => (le_abs_self _).trans (hpoint j)) (hwshift.mul_left b)
  have hlower : (∑' j, -a (j+k)) ≤ ∑' j, b*w (j+k) :=
    hshift.neg.tsum_le_tsum (fun j => (neg_le_abs _).trans (hpoint j)) (hwshift.mul_left b)
  rw [tsum_mul_left] at hupper hlower
  rw [tsum_neg] at hlower
  have ht : |∑' j, a (j+k)| ≤ b*(∑' j,w (j+k)) :=
    abs_le.mpr ⟨by linarith, hupper⟩
  have he : (∑ j ∈ Finset.range k,a j)-(∑' j,a j) = -(∑' j,a (j+k)) := by linarith
  rw [he,abs_neg]
  exact ht.trans (mul_le_mul_of_nonneg_left hwle hb)

/-- Uniform positive Euler saving derived from a coefficient norm,
with no assumption of the final truncation estimate. -/
theorem euler_uniform_of_coefficients (H : EulerCoefficientInput K) :
    UniformBound K (fun n h => shortMain K n h-mainTerm K n h) (1/16) := by
  obtain ⟨A,hA,hbound⟩ := H.weightedUniform
  refine ⟨A,hA,?_⟩
  intro n h hh
  let q := fieldSize K
  let k := cutoff n+1
  have hq := fieldSize_gt_one K
  have hq0 : 0 < q := by dsimp [q]; linarith
  have hk : (n : ℝ)/2 ≤ (k : ℝ) := by
    have hn : n ≤ 2*k := by dsimp [k]; unfold cutoff; omega
    have ht : (n : ℝ) ≤ 2*(k : ℝ) := by exact_mod_cast hn
    linarith
  have hs := H.derivativeSum h hh.1
  have ht := weighted_series_tail q hq (eulerDerivativeCoeff K h)
    hs.summable (H.weightedSummable h hh.1) k
  rw [hs.tsum_eq] at ht
  have hf : shortMain K n h-mainTerm K n h =
      -(q^n)*((∑ j ∈ Finset.range k, eulerDerivativeCoeff K h j)+singularSeries K h) := by
    unfold shortMain mainTerm eulerDerivativeCoeff eulerCoeff
    dsimp [q,k]
    ring
  change |shortMain K n h-mainTerm K n h| ≤ _
  rw [hf,abs_mul,abs_neg,abs_of_nonneg (pow_nonneg hq0.le _)]
  have hb : 0 ≤ qpow q (-(k : ℝ)/4) := qpow_nonneg q _ hq0.le
  have hcoef := hbound n h hh
  calc
    _ ≤ q^n*(qpow q (-(k : ℝ)/4) *
        ∑' j, |eulerDerivativeCoeff K h j| * qpow q ((j : ℝ)/4)) :=
      mul_le_mul_of_nonneg_left (by simpa only [sub_neg_eq_add] using ht) (pow_nonneg hq0.le _)
    _ ≤ q^n*(qpow q (-(k : ℝ)/4)*(A*qpow q ((n : ℝ)/32))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcoef hb) (pow_nonneg hq0.le _)
    _ = A*qpow q ((n : ℝ)-(k : ℝ)/4+(n : ℝ)/32) := by
      rw [← qpow_nat q n]
      calc
        _ = A*((qpow q (n : ℝ)*qpow q (-(k : ℝ)/4))*qpow q ((n : ℝ)/32)) := by ring
        _ = _ := by rw [← qpow_add q _ _ hq0,← qpow_add q _ _ hq0]; congr 2 <;> ring
    _ ≤ A*rate K (1/16) n := by
      apply mul_le_mul_of_nonneg_left _ hA
      exact qpow_mono q hq.le (by linarith)

theorem uniform_weaken (E : ℕ → Polynomial K → ℝ) (c d : ℝ)
    (hcd : c ≤ d) (H : UniformBound K E d) : UniformBound K E c := by
  obtain ⟨A,hA,hb⟩ := H
  refine ⟨A,hA,?_⟩
  intro n h hh
  apply (hb n h hh).trans
  apply mul_le_mul_of_nonneg_left _ hA
  apply qpow_mono (fieldSize K) (fieldSize_gt_one K).le
  nlinarith only [mul_le_mul_of_nonneg_right hcd (show 0 ≤ (n : ℝ) by positivity)]

/-- Integrated conditional asymptotic. Mean, divisor split, short
aggregation, long polynomial absorption and proper-power conversion
are theorem calls. No aggregate error bound is a separate argument. -/
theorem prime_pairs_from_geometric_and_euler (p : ℕ) [CharP K p]
    (hfield : FieldSizeHypothesis K p)
    (S : ResidueTrace K) (R : RootTraceData K) (U : UnitTraceData K)
    (hbase : ResidueBaseIdentity K S) (hr : RootTraceFormula K S R)
    (hw : RootLowWeights K R) (hh : BoundaryHighComparison K R)
    (hu : UnitTraceFormula K S U) (hc : UnitCoefficientBound K U)
    (hl : LerayMultiplicity K U) (hq : QuadricBettiInput K U)
    (Hlong : LongExpansionInput K p) (HE : EulerCoefficientInput K) :
    ∃ c : ℝ, 0 < c ∧ TheoremOne K ∧ PrimePairAsymptotic K c := by
  let delta := paperDelta (fieldSize K) (paperBase p)
  let c1 := longSaving (fieldSize K) p
  obtain ⟨hd,hs⟩ := proposition_one_from_geometric_inputs K p hfield S R U
    hbase hr hw hh hu hc hl hq (meanIdentityInput_proved K)
  obtain ⟨hc1,hlong⟩ := proposition_two_conditional K p hfield Hlong
  have hp : 3 ≤ p := by
    have hp2 := hfield.1.two_le
    obtain ⟨k,hk⟩ := hfield.2.1
    omega
  have hd' : delta ≤ 1/4 := by
    have ht := (paper_delta_properties (fieldSize K) (paperBase p)
      (paper_base_large p hp) hfield.2.2).2.2.1
    dsimp [delta]
    linarith
  let c : ℝ := min (delta/6) (min (c1/2) (1/16))
  have hcpos : 0 < c := by dsimp [c]; exact lt_min (by linarith) (lt_min (by linarith) (by norm_num))
  have hcs : c ≤ delta/6 := min_le_left _ _
  have hcl : c ≤ c1/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hce : c ≤ 1/16 := (min_le_right _ _).trans (min_le_right _ _)
  have hshort := uniform_weaken K _ c (delta/6) hcs
    (short_uniform_of_progression K delta hd hd' hs)
  have hlong' := long_uniform_of_estimate K c c1 (fieldSize_gt_one K) (by linarith) hlong
  have he := uniform_weaken K _ c (1/16) hce (euler_uniform_of_coefficients K HE)
  have hcorr := assemble K c (correlation_split K) hshort hlong' he
  refine ⟨c,hcpos,⟨c,hcpos,hcorr⟩,?_⟩
  exact unweight_pair_count K c (weighted_pair_count_of_inputs K c hcorr
    (prime_power_uniform K c (by linarith)))

#print axioms weighted_series_tail
#print axioms euler_uniform_of_coefficients
#print axioms uniform_weaken
#print axioms prime_pairs_from_geometric_and_euler
end
end TwinGoldFqt
