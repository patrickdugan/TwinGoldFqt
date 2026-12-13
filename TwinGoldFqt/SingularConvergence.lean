import TwinGoldFqt.EulerArithmetic

/-! Actual convergence and strict positivity of the infinite singular
series. No totalized-product convention is used as a convergence
argument. The prime count is bounded by the exact monic count. -/
namespace TwinGoldFqt
noncomputable section
attribute [local instance] Classical.propDecidable
variable (K : Type*) [Field K] [Fintype K]

def monicDecay (r : ℝ) (P : Polynomial K) : ℝ :=
  if P.Monic then r^P.natDegree else 0

theorem monicDecay_summable (r : ℝ) (hr : 0 ≤ r) (hqr : fieldSize K*r < 1) :
    Summable (monicDecay K r) := by
  classical
  have hq : 0 ≤ fieldSize K := by have := fieldSize_gt_one K; linarith
  have hg := summable_geometric_of_lt_one (mul_nonneg hq hr) hqr
  apply summable_of_sum_le (c := ∑' j : ℕ, (fieldSize K*r)^j)
  · intro P
    unfold monicDecay
    split_ifs <;> positivity
  · intro s
    let S := s.filter (fun P => P.Monic)
    let T := S.image Polynomial.natDegree
    have he : s.sum (monicDecay K r) = S.sum (fun P => r^P.natDegree) := by
      unfold monicDecay
      rw [Finset.sum_filter]
    rw [he]
    have hmap : ∀ P ∈ S, P.natDegree ∈ T := fun P hP => Finset.mem_image.mpr ⟨P,hP,rfl⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmap (fun P => r^P.natDegree)]
    calc
      _ ≤ T.sum (fun j => (fieldSize K*r)^j) := by
        apply Finset.sum_le_sum
        intro j hj
        let U := S.filter (fun P => P.natDegree=j)
        have hsub : U ⊆ monics K j := by
          intro P hp
          obtain ⟨hm,hd⟩ := Finset.mem_filter.mp hp
          exact (mem_monics_iff K j P).mpr ⟨(Finset.mem_filter.mp hm).2,hd⟩
        have hc : (U.card : ℝ) ≤ fieldSize K^j := by
          have hn := Finset.card_le_card hsub
          rw [monics_card] at hn
          unfold fieldSize
          exact_mod_cast hn
        change U.sum (fun P => r^P.natDegree) ≤ _
        calc
          _ = U.sum (fun _ => r^j) := by
            apply Finset.sum_congr rfl
            intro P hp
            rw [(Finset.mem_filter.mp hp).2]
          _ = (U.card : ℝ)*r^j := by simp [nsmul_eq_mul]
          _ ≤ fieldSize K^j*r^j := mul_le_mul_of_nonneg_right hc (pow_nonneg hr _)
          _ = _ := by rw [mul_pow]
      _ ≤ _ := hg.sum_le_tsum T (fun _ _ => pow_nonneg (mul_nonneg hq hr) _)

def singularDeviation (P : Polynomial K) : ℝ :=
  if P.Monic ∧ Irreducible P then 1/(primeNorm K P-1)^2 else 0

theorem primeNorm_ge_q (P : Polynomial K) (hi : Irreducible P) :
    fieldSize K ≤ primeNorm K P := by
  unfold primeNorm
  have hp := hi.natDegree_pos
  have hq := fieldSize_gt_one K
  calc
    _ = fieldSize K^1 := by simp
    _ ≤ _ := pow_le_pow_right₀ hq.le hp

theorem singularDeviation_nonneg (P : Polynomial K) :
    0 ≤ singularDeviation K P := by
  unfold singularDeviation
  split_ifs <;> positivity

theorem singularDeviation_summable :
    Summable (singularDeviation K) := by
  classical
  let q := fieldSize K
  have hq := fieldSize_gt_one K
  have hq0 : 0 < q := by dsimp [q]; linarith
  have hq2 : 2 ≤ q := by
    dsimp [q,fieldSize]
    exact_mod_cast (show 2 ≤ Fintype.card K from Fintype.one_lt_card)
  have hr : 0 ≤ q⁻¹^2 := by positivity
  have hqr : fieldSize K*(q⁻¹^2) < 1 := by
    change q*(q⁻¹^2) < 1
    rw [show q*(q⁻¹^2)=q⁻¹ by field_simp <;> ring]
    exact inv_lt_one_of_one_lt₀ hq
  have hs := (monicDecay_summable K (q⁻¹^2) hr hqr).mul_left 4
  apply Summable.of_nonneg_of_le (singularDeviation_nonneg K) _ hs
  intro P
  unfold singularDeviation monicDecay
  by_cases hP : P.Monic ∧ Irreducible P
  · rw [if_pos hP,if_pos hP.1]
    let Q := primeNorm K P
    have hQ : 2 ≤ Q := hq2.trans (primeNorm_ge_q K P hP.2)
    have hQ0 : 0 < Q := by linarith
    have hQ1 : 0 < (Q-1)^2 := pow_pos (by linarith) _
    have he : (q⁻¹^2)^P.natDegree = (Q^2)⁻¹ := by
      dsimp [Q,primeNorm,q]
      rw [← pow_mul,Nat.mul_comm 2 _,pow_mul,inv_pow,inv_pow]
    rw [he]
    change 1/(Q-1)^2 ≤ 4*(Q^2)⁻¹
    rw [← div_eq_mul_inv]
    apply (div_le_div_iff₀ hQ1 (by positivity : 0 < Q^2)).mpr
    nlinarith only [sq_nonneg (Q-2),hQ]
  · rw [if_neg hP]
    split_ifs <;> positivity

theorem singularFactor_pos (h P : Polynomial K) (hq : 3 ≤ fieldSize K) :
    0 < singularFactor K h P := by
  classical
  unfold singularFactor
  split_ifs with hp hd
  · have hQ := hq.trans (primeNorm_ge_q K P hp.2)
    have hQ0 : 0 < primeNorm K P := by linarith
    have hlt := (div_lt_iff₀ hQ0).mpr (by linarith : (1 : ℝ) < 1*primeNorm K P)
    exact div_pos zero_lt_one (by linarith)
  · have hQ := hq.trans (primeNorm_ge_q K P hp.2)
    have hh : 1 < (primeNorm K P-1)^2 := by nlinarith
    have hlt := (div_lt_iff₀ (by linarith : 0 < (primeNorm K P-1)^2)).mpr
      (by linarith : (1 : ℝ) < 1*(primeNorm K P-1)^2)
    linarith
  · norm_num

theorem singularFactor_regular (h P : Polynomial K) (hh : h ≠ 0)
    (hp : P ∉ primeDivisors K h) :
    singularFactor K h P = 1-singularDeviation K P := by
  classical
  unfold singularFactor singularDeviation
  by_cases hm : P.Monic ∧ Irreducible P
  · have hd : ¬ P ∣ h := fun hd => hp ((primeDivisor_mem_iff K P h hh hm.1 hm.2).mpr hd)
    simp [hm,hd]
  · simp [hm]

theorem singularLog_summable (h : Polynomial K) (hh : h ≠ 0) :
    Summable (fun P => Real.log (singularFactor K h P)) := by
  classical
  have hs := Real.summable_log_one_add_of_summable (singularDeviation_summable K).neg
  apply hs.congr_cofinite
  change ∀ᶠ P : Polynomial K in Filter.cofinite,
    Real.log (1 + -singularDeviation K P) = Real.log (singularFactor K h P)
  rw [Filter.eventually_cofinite]
  apply Set.Finite.subset (primeDivisors K h).finite_toSet
  intro P hp
  by_contra! hnot
  apply hp
  rw [singularFactor_regular K h P hh hnot]
  congr 1
  ring

/-- A genuine convergent, strictly positive Euler product. -/
theorem singularSeries_convergent_pos (h : Polynomial K) (hh : h ≠ 0)
    (hq : 3 ≤ fieldSize K) :
    HasProd (singularFactor K h) (singularSeries K h) ∧ 0 < singularSeries K h := by
  have hp : ∀ P, 0 < singularFactor K h P := fun P => singularFactor_pos K h P hq
  have hs := singularLog_summable K h hh
  have hm := Real.multipliable_of_summable_log hp hs
  refine ⟨hm.hasProd,?_⟩
  unfold singularSeries
  rw [← Real.rexp_tsum_eq_tprod hp hs]
  exact Real.exp_pos _

#print axioms monicDecay_summable
#print axioms primeNorm_ge_q
#print axioms singularDeviation_nonneg
#print axioms singularDeviation_summable
#print axioms singularFactor_pos
#print axioms singularFactor_regular
#print axioms singularLog_summable
#print axioms singularSeries_convergent_pos
end
end TwinGoldFqt
