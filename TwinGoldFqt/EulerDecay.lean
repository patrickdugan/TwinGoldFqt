import TwinGoldFqt.EulerMajorant

/-! Convert the absolute finite-box bound to an exponential coefficient
bound and the precise uniform weighted l1 input used in EulerTail.
All constants depend on the field only. -/
namespace TwinGoldFqt
noncomputable section
variable (K : Type*) [Field K] [Fintype K]

def eulerDecayRate : ℝ := qpow (fieldSize K) (-(1/2:ℝ))
def eulerQuarterRadius : ℝ := qpow (fieldSize K) (1/4)
def eulerMassConst : ℝ :=
  Real.exp (4*∑' P, monicDecay K (eulerDecayRate K/fieldSize K) P)

theorem eulerDecayRate_pos : 0 < eulerDecayRate K := by
  unfold eulerDecayRate qpow
  exact Real.rpow_pos_of_pos (by have := fieldSize_gt_one K; linarith) _

theorem eulerDecayRate_le_half (hq : 4 ≤ fieldSize K) : eulerDecayRate K ≤ 1/2 := by
  unfold eulerDecayRate qpow
  have hh := Real.rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ)<4) hq
    (by norm_num : -(1/2:ℝ)≤0)
  calc
    _ ≤ Real.rpow 4 (-(1/2:ℝ)) := hh
    _ = _ := by
      change (4:ℝ)^(-(1/2:ℝ))=_
      rw [Real.rpow_neg (by norm_num : (0:ℝ)≤4),← Real.sqrt_eq_rpow]
      norm_num

theorem eulerDecayRate_cancel :
    fieldSize K * eulerDecayRate K * eulerDecayRate K = 1 := by
  have hq0 : 0 < fieldSize K := by have := fieldSize_gt_one K; linarith
  unfold eulerDecayRate
  calc
    _ = qpow (fieldSize K) 1 * qpow (fieldSize K) (-(1/2:ℝ)) *
        qpow (fieldSize K) (-(1/2:ℝ)) := by rw [show qpow (fieldSize K) 1 = fieldSize K from Real.rpow_one _]
    _ = qpow (fieldSize K) 0 := by
      rw [← qpow_add _ _ _ hq0,← qpow_add _ _ _ hq0]
      congr 1 <;> ring
    _ = 1 := Real.rpow_zero _

theorem eulerHCoeff_bound (h : Polynomial K) (hh : h ≠ 0)
    (hq : 4 ≤ fieldSize K) (j : ℕ) :
    |eulerHCoeff K h j| ≤
      (eulerMassConst K*(2:ℝ)^(primeDivisors K h).card)*(eulerDecayRate K)^j := by
  classical
  let q := fieldSize K
  let t := eulerDecayRate K
  let B := eulerMassConst K*(2:ℝ)^(primeDivisors K h).card
  have ht : 0 ≤ t := (eulerDecayRate_pos K).le
  have hq0 : 0 < q := by dsimp [q]; linarith
  have hmass := hWeight_finite_uniform K h hh t ht (eulerDecayRate_le_half K hq)
    (by linarith) (monics K j) (fun f hf => ((mem_monics_iff K j f).mp hf).1)
  have hsum : |q^j*eulerHCoeff K h j*t^j| ≤ B := by
    rw [eulerHCoeff_arithmetic K h j,Finset.sum_mul]
    have he : ∀ f ∈ monics K j, eulerHWeight K h f*t^j =
        eulerHWeight K h f*t^f.natDegree := by
      intro f hf
      rw [((mem_monics_iff K j f).mp hf).2]
    rw [Finset.sum_congr rfl he]
    calc
      _ ≤ (monics K j).sum (fun f => |eulerHWeight K h f*t^f.natDegree|) := by
        simpa only [Real.norm_eq_abs] using norm_sum_le (monics K j)
          (fun f => eulerHWeight K h f*t^f.natDegree)
      _ ≤ B := by simpa only [B,eulerMassConst,mul_comm] using hmass
  rw [abs_mul,abs_mul,abs_of_nonneg (pow_nonneg hq0.le _),
    abs_of_nonneg (pow_nonneg ht _)] at hsum
  have hc : q^j*t^j*t^j=1 := by
    rw [← mul_pow,← mul_pow]
    change (fieldSize K*eulerDecayRate K*eulerDecayRate K)^j=1
    rw [eulerDecayRate_cancel K,one_pow]
  change |eulerHCoeff K h j| ≤ B*t^j
  calc
    _ = (q^j*|eulerHCoeff K h j| * t^j)*t^j := by
      calc
        _ = (q^j*t^j*t^j)*|eulerHCoeff K h j| := by rw [hc,one_mul]
        _ = _ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hsum (pow_nonneg ht _)

theorem eulerHCoeff_summable (h : Polynomial K) (hh : h ≠ 0)
    (hq : 4 ≤ fieldSize K) : Summable (eulerHCoeff K h) := by
  let t := eulerDecayRate K
  have ht := (eulerDecayRate_pos K).le
  have ht' : t < 1 := lt_of_le_of_lt (eulerDecayRate_le_half K hq) (by norm_num)
  have hs := (summable_geometric_of_lt_one ht ht').mul_left
    (eulerMassConst K*(2:ℝ)^(primeDivisors K h).card)
  apply Summable.of_norm_bounded _ hs
  intro j
  rw [Real.norm_eq_abs]
  exact eulerHCoeff_bound K h hh hq j

def eulerWeightedDerivative (h : Polynomial K) (j : ℕ) : ℝ :=
  |eulerDerivativeCoeff K h j| * qpow (fieldSize K) ((j:ℝ)/4)

theorem eulerQuarterRadius_pow (j : ℕ) :
    (eulerQuarterRadius K)^j = qpow (fieldSize K) ((j:ℝ)/4) := by
  unfold eulerQuarterRadius qpow
  change ((fieldSize K)^(1/4:ℝ))^j = (fieldSize K)^((j:ℝ)/4)
  rw [← Real.rpow_mul_natCast (by have := fieldSize_gt_one K; linarith)]
  congr 1
  ring

theorem eulerQuarter_mul_decay :
    eulerQuarterRadius K*eulerDecayRate K = qpow (fieldSize K) (-(1/4:ℝ)) := by
  unfold eulerQuarterRadius eulerDecayRate
  rw [← qpow_add _ _ _ (by have := fieldSize_gt_one K; linarith)]
  congr 1
  ring

theorem euler_weighted_derivative_bound (h : Polynomial K) (hh : h ≠ 0)
    (hq : 4 ≤ fieldSize K) (j : ℕ) :
    eulerWeightedDerivative K h (j+1) ≤
      (eulerMassConst K*(2:ℝ)^(primeDivisors K h).card) *
        (1+eulerDecayRate K)*eulerQuarterRadius K *
          (((j:ℝ)+1)*(qpow (fieldSize K) (-(1/4:ℝ)))^j) := by
  let B := eulerMassConst K*(2:ℝ)^(primeDivisors K h).card
  let t := eulerDecayRate K
  let u := eulerQuarterRadius K
  have ht : 0 ≤ t := (eulerDecayRate_pos K).le
  have hu : 0 ≤ u := qpow_nonneg _ _ (by linarith)
  have hB : 0 ≤ B := by dsimp [B,eulerMassConst]; positivity
  have ha : eulerCoeff K h (j+1) = eulerHCoeff K h (j+1)-eulerHCoeff K h j := by
    have he := eulerHCoeff_succ K h j
    linarith
  have hb : |eulerCoeff K h (j+1)| ≤ B*(1+t)*t^j := by
    rw [ha]
    calc
      _ ≤ |eulerHCoeff K h (j+1)|+|eulerHCoeff K h j| := abs_sub _ _
      _ ≤ B*t^(j+1)+B*t^j := add_le_add (eulerHCoeff_bound K h hh hq (j+1))
        (eulerHCoeff_bound K h hh hq j)
      _ = _ := by rw [pow_succ]; ring
  unfold eulerWeightedDerivative eulerDerivativeCoeff
  rw [abs_mul,abs_of_nonneg (by positivity : 0≤((j+1:ℕ):ℝ)),← eulerQuarterRadius_pow K]
  change (((j+1:ℕ):ℝ)*|eulerCoeff K h (j+1)|)*u^(j+1) ≤ _
  calc
    _ ≤ (((j+1:ℕ):ℝ)*(B*(1+t)*t^j))*u^(j+1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by positivity)) (pow_nonneg hu _)
    _ = B*(1+t)*u*(((j:ℝ)+1)*(u*t)^j) := by
      rw [mul_pow,pow_succ,Nat.cast_add,Nat.cast_one]
      ring
    _ = _ := by rw [show u*t=qpow (fieldSize K) (-(1/4:ℝ)) from eulerQuarter_mul_decay K]

def eulerDerivativeConst : ℝ :=
  eulerMassConst K*(1+eulerDecayRate K)*eulerQuarterRadius K *
    ∑' j : ℕ, ((j:ℝ)+1)*(qpow (fieldSize K) (-(1/4:ℝ)))^j

theorem eulerDerivative_majorant_summable :
    Summable (fun j : ℕ => ((j:ℝ)+1)*(qpow (fieldSize K) (-(1/4:ℝ)))^j) := by
  let v := qpow (fieldSize K) (-(1/4:ℝ))
  have hv : 0 ≤ v := qpow_nonneg _ _ (by have := fieldSize_gt_one K; linarith)
  have hv' : v < 1 := Real.rpow_lt_one_of_one_lt_of_neg (fieldSize_gt_one K) (by norm_num)
  have h1 : Summable (fun j : ℕ => (j:ℝ)*v^j) := by
    simpa only [pow_one] using
      (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1
        (show ‖v‖<1 by rw [Real.norm_eq_abs,abs_of_nonneg hv]; exact hv'))
  have h2 := summable_geometric_of_lt_one hv hv'
  convert h1.add h2 using 1
  funext j
  ring

theorem eulerWeightedDerivative_summable (h : Polynomial K) (hh : h ≠ 0)
    (hq : 4 ≤ fieldSize K) : Summable (eulerWeightedDerivative K h) := by
  apply (summable_nat_add_iff 1).mp
  let B := (eulerMassConst K*(2:ℝ)^(primeDivisors K h).card) *
    (1+eulerDecayRate K)*eulerQuarterRadius K
  apply Summable.of_nonneg_of_le (fun j => by
    unfold eulerWeightedDerivative
    exact mul_nonneg (abs_nonneg _) (qpow_nonneg _ _ (by linarith))) _
    ((eulerDerivative_majorant_summable K).mul_left B)
  intro j
  exact euler_weighted_derivative_bound K h hh hq j

theorem eulerWeightedDerivative_tsum_bound (h : Polynomial K) (hh : h ≠ 0)
    (hq : 4 ≤ fieldSize K) :
    (∑' j, eulerWeightedDerivative K h j) ≤
      eulerDerivativeConst K*(2:ℝ)^(primeDivisors K h).card := by
  let B := (eulerMassConst K*(2:ℝ)^(primeDivisors K h).card) *
    (1+eulerDecayRate K)*eulerQuarterRadius K
  have hs := eulerWeightedDerivative_summable K h hh hq
  have hsum := hs.sum_add_tsum_nat_add 1
  have hzero : eulerWeightedDerivative K h 0 = 0 := by
    simp [eulerWeightedDerivative,eulerDerivativeCoeff]
  rw [Finset.sum_range_one,hzero,zero_add] at hsum
  rw [← hsum]
  have hb := ((summable_nat_add_iff 1).mpr hs).tsum_le_tsum
    (euler_weighted_derivative_bound K h hh hq)
    ((eulerDerivative_majorant_summable K).mul_left B)
  rw [tsum_mul_left] at hb
  exact hb.trans_eq (by dsimp [B,eulerDerivativeConst]; ring)

theorem eulerDerivative_weightedUniform (hq : 4 ≤ fieldSize K) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n h, admissible K n h →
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
  intro n h hh
  have he := hb n h hh.1 (by have := hh.2; omega)
  calc
    _ ≤ eulerDerivativeConst K*(2:ℝ)^(primeDivisors K h).card :=
      eulerWeightedDerivative_tsum_bound K h hh.1 hq
    _ ≤ eulerDerivativeConst K*(C*qpow (fieldSize K) ((1/32:ℝ)*(n:ℝ))) :=
      mul_le_mul_of_nonneg_left he hE
    _ = _ := by rw [show (1/32:ℝ)*(n:ℝ)=(n:ℝ)/32 by ring]; ring

/-- Exact Abel summation identity, proved for the actual coefficients.
Only the identification of the sum of H_j with the singular series
remains after the uniform norm estimate. -/
theorem euler_derivative_telescoping (h : Polynomial K) (N : ℕ) :
    (∑ j ∈ Finset.range (N+1), eulerDerivativeCoeff K h j) =
      (N:ℝ)*eulerHCoeff K h N-(∑ j ∈ Finset.range N,eulerHCoeff K h j) := by
  induction N with
  | zero => simp [eulerDerivativeCoeff]
  | succ N ih =>
    rw [Finset.sum_range_succ,ih,Finset.sum_range_succ]
    have he := eulerHCoeff_succ K h N
    unfold eulerDerivativeCoeff
    push_cast
    nlinarith

#print axioms eulerDecayRate_pos
#print axioms eulerDecayRate_le_half
#print axioms eulerDecayRate_cancel
#print axioms eulerHCoeff_bound
#print axioms eulerHCoeff_summable
#print axioms eulerQuarterRadius_pow
#print axioms eulerQuarter_mul_decay
#print axioms euler_weighted_derivative_bound
#print axioms eulerDerivative_majorant_summable
#print axioms eulerWeightedDerivative_summable
#print axioms eulerWeightedDerivative_tsum_bound
#print axioms eulerDerivative_weightedUniform
#print axioms euler_derivative_telescoping

end
end TwinGoldFqt
