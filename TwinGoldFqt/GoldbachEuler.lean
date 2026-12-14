import TwinGoldFqt.EulerEvaluation
import TwinGoldFqt.GoldbachShort

/-! The arithmetic Euler estimates extend to nonzero targets of degree at
most n, including the full Goldbach target. No geometric input is used. -/
namespace TwinGoldFqt
noncomputable section
variable (K : Type*) [Field K] [Fintype K]

theorem eulerDerivative_weightedUniform_degree_le (hq : 4 ≤ fieldSize K) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (n : ℕ) (h : Polynomial K), h ≠ 0 → h.natDegree ≤ n →
    (∑' j, eulerWeightedDerivative K h j) ≤
      A*qpow (fieldSize K) ((n:ℝ)/32) := by
  obtain ⟨C,hC,hb⟩ := two_pow_prime_count_uniform K (1/32) (by norm_num) (by linarith)
  have hE : 0 ≤ eulerDerivativeConst K := by
    unfold eulerDerivativeConst
    apply mul_nonneg
    · apply mul_nonneg
      · exact mul_nonneg (by unfold eulerMassConst; positivity) (by
          have := eulerDecayRate_pos K
          linarith)
      · exact qpow_nonneg _ _ (by linarith)
    · exact tsum_nonneg (fun j => mul_nonneg (by positivity)
        (pow_nonneg (qpow_nonneg _ _ (by linarith)) _))
  refine ⟨eulerDerivativeConst K*C,mul_nonneg hE hC,?_⟩
  intro n h hh hdeg
  have he := hb n h hh (by omega)
  calc
    _ ≤ eulerDerivativeConst K*(2:ℝ)^(primeDivisors K h).card :=
      eulerWeightedDerivative_tsum_bound K h hh hq
    _ ≤ eulerDerivativeConst K*(C*qpow (fieldSize K) ((1/32:ℝ)*(n:ℝ))) :=
      mul_le_mul_of_nonneg_left he hE
    _ = _ := by rw [show (1/32:ℝ)*(n:ℝ)=(n:ℝ)/32 by ring]; ring

theorem euler_uniform_degree_le (hq4 : 4 ≤ fieldSize K) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n h, h ≠ 0 → h.natDegree ≤ n →
    |shortMain K n h-mainTerm K n h| ≤ A*rate K (1/16) n := by
  obtain ⟨A,hA,hbound⟩ := eulerDerivative_weightedUniform_degree_le K hq4
  refine ⟨A,hA,?_⟩
  intro n h hh hdeg
  let q := fieldSize K
  let k := cutoff n+1
  have hq := fieldSize_gt_one K
  have hq0 : 0 < q := by dsimp [q]; linarith
  have hk : (n : ℝ)/2 ≤ (k : ℝ) := by
    have hn : n ≤ 2*k := by dsimp [k]; unfold cutoff; omega
    have ht : (n : ℝ) ≤ 2*(k : ℝ) := by exact_mod_cast hn
    linarith
  have hs := eulerDerivative_sum_eq_singular K h hh hq4
  have ht := weighted_series_tail q hq (eulerDerivativeCoeff K h)
    hs.summable (eulerWeightedDerivative_summable K h hh hq4) k
  rw [hs.tsum_eq] at ht
  have hf : shortMain K n h-mainTerm K n h =
      -(q^n)*((∑ j ∈ Finset.range k, eulerDerivativeCoeff K h j)+singularSeries K h) := by
    unfold shortMain mainTerm eulerDerivativeCoeff eulerCoeff
    dsimp [q,k]
    ring
  change |shortMain K n h-mainTerm K n h| ≤ _
  rw [hf,abs_mul,abs_neg,abs_of_nonneg (pow_nonneg hq0.le _)]
  have hb : 0 ≤ qpow q (-(k : ℝ)/4) := qpow_nonneg q _ hq0.le
  have hcoef := hbound n h hh hdeg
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

theorem goldbach_euler_uniform (hq4 : 4 ≤ fieldSize K)
    (h2 : (2 : K) ≠ 0) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n h, h ∈ residues K n →
    |shortMain K n (goldbachTarget K n h) -
      mainTerm K n (goldbachTarget K n h)| ≤ A * rate K (1/16) n := by
  obtain ⟨A,hA,hb⟩ := euler_uniform_degree_le K hq4
  refine ⟨A,hA,?_⟩
  intro n h hh
  obtain ⟨hne,hdeg⟩ := goldbach_target_properties K n h hh h2
  exact hb n (goldbachTarget K n h) hne hdeg

#print axioms eulerDerivative_weightedUniform_degree_le
#print axioms euler_uniform_degree_le
#print axioms goldbach_euler_uniform
end
end TwinGoldFqt
