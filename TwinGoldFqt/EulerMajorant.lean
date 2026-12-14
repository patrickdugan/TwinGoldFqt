import TwinGoldFqt.SingularConvergence

/-!
Absolute Euler majorant without an infinite formal-power-series API.
Encode monic polynomials in a finite box of prime exponents, apply
finite product distributivity, and dominate the local factors by a
summable prime-deviation series. All constants are uniform in h.
-/
namespace TwinGoldFqt
noncomputable section
attribute [local instance] Classical.propDecidable
variable (K : Type*) [Field K] [Fintype K]

theorem multiplicity_zero_of_not_mem (f P : Polynomial K) (hf : f ≠ 0)
    (hp : P ∉ primeDivisors K f) : factorMultiplicity K f P = 0 := by
  classical
  unfold factorMultiplicity
  apply Multiset.count_eq_zero_of_notMem
  intro hm
  apply hp
  rw [← factorSupport_eq_primeDivisors K f hf]
  exact Multiset.mem_toFinset.mpr hm

theorem multiplicity_le_degree (f P : Polynomial K) (hf : f.Monic) :
    factorMultiplicity K f P ≤ f.natDegree := by
  classical
  by_cases hP : P ∈ primeDivisors K f
  · let F := canonicalPrimePowers K f hf
    have hp : P ∈ F.primes := by
      change P ∈ factorSupport K f
      rwa [factorSupport_eq_primeDivisors K f hf.ne_zero]
    have hd := primePower_dvd K f F P hp
    change P^factorMultiplicity K f P ∣ f at hd
    obtain ⟨hm,hi,_⟩ := primeDivisor_properties K f P hP
    have hdeg := Polynomial.natDegree_le_of_dvd hd hf.ne_zero
    rw [hm.natDegree_pow] at hdeg
    exact (by
      calc
        factorMultiplicity K f P = factorMultiplicity K f P*1 := by simp
        _ ≤ factorMultiplicity K f P*P.natDegree :=
          Nat.mul_le_mul_left _ hi.natDegree_pos
        _ ≤ _ := hdeg)
  · rw [multiplicity_zero_of_not_mem K f P hf.ne_zero hP]
    omega

theorem monic_power_box_product (f : Polynomial K) (hf : f.Monic)
    (T : Finset (Polynomial K)) (ht : primeDivisors K f ⊆ T) :
    (∏ P ∈ T, P^factorMultiplicity K f P) = f := by
  classical
  have h := factor_product K f
  rw [hf.leadingCoeff,map_one,one_mul,factorSupport_eq_primeDivisors K f hf.ne_zero] at h
  rw [← Finset.prod_subset ht (fun P _ hp => by
    rw [multiplicity_zero_of_not_mem K f P hf.ne_zero hp,pow_zero])]
  exact h

/-- Signed local contribution for a given prime power. -/
def hPowerWeight (h P : Polynomial K) (t : ℝ) (e : ℕ) : ℝ :=
  if e=0 then 1 else (1+eulerStep K h P)*t^(e*P.natDegree)

theorem hPowerWeight_zero (h P : Polynomial K) (t : ℝ) :
    hPowerWeight K h P t 0 = 1 := by simp [hPowerWeight]

theorem hPowerWeight_succ (h P : Polynomial K) (t : ℝ) (e : ℕ) :
    hPowerWeight K h P t (e+1) =
      (1+eulerStep K h P)*(t^P.natDegree)^(e+1) := by
  rw [hPowerWeight,if_neg (Nat.succ_ne_zero e),Nat.mul_comm,pow_mul]

theorem hWeight_box_product (h f : Polynomial K) (hf : f.Monic)
    (T : Finset (Polynomial K)) (ht : primeDivisors K f ⊆ T)
    (hT : ∀ P ∈ T, P.Monic) (t : ℝ) :
    eulerHWeight K h f*t^f.natDegree =
      ∏ P ∈ T, hPowerWeight K h P t (factorMultiplicity K f P) := by
  classical
  have hd : (∏ P ∈ T, P^factorMultiplicity K f P).natDegree =
      ∑ P ∈ T, factorMultiplicity K f P*P.natDegree := by
    rw [Polynomial.natDegree_prod_of_monic
      (s := T) (f := fun P => P^factorMultiplicity K f P)
      (fun P hP => (hT P hP).pow _)]
    apply Finset.sum_congr rfl
    intro P hp
    exact (hT P hp).natDegree_pow _
  rw [monic_power_box_product K f hf T ht] at hd
  have he : eulerHWeight K h f =
      ∏ P ∈ T, if factorMultiplicity K f P=0 then 1 else 1+eulerStep K h P := by
    unfold eulerHWeight
    rw [← Finset.prod_subset ht (fun P _ hp => by
      rw [multiplicity_zero_of_not_mem K f P hf.ne_zero hp,if_pos rfl])]
    apply Finset.prod_congr rfl
    intro P hp
    have hP := primeDivisor_properties K f P hp
    have hn := (multiplicity_positive_iff K f P hf.ne_zero hP.1 hP.2.1).mpr hP.2.2
    rw [if_neg hn.ne']
  rw [he,hd,← Finset.prod_pow_eq_pow_sum,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro P hp
  unfold hPowerWeight
  split_ifs with hz
  · simp [hz]
  · rfl

/-- Finite-box upper bound for a set of monic polynomials. The
box has every exponent between 0 and the maximal polynomial degree.
No independence assumption on the original subset is needed. -/
theorem finite_hWeight_box (h : Polynomial K) (s T : Finset (Polynomial K))
    (hs : ∀ f ∈ s, f.Monic)
    (ht : ∀ f ∈ s, primeDivisors K f ⊆ T)
    (hT : ∀ P ∈ T, P.Monic) (N : ℕ)
    (hN : ∀ f ∈ s, f.natDegree ≤ N) (t : ℝ) :
    (∑ f ∈ s, |eulerHWeight K h f*t^f.natDegree|) ≤
      ∏ P ∈ T, ∑ e ∈ Finset.range (N+1), |hPowerWeight K h P t e| := by
  classical
  let code : ↥s → (↥T → Fin (N+1)) := fun f P =>
    ⟨factorMultiplicity K f.val P.val,
      Nat.lt_succ_of_le ((multiplicity_le_degree K f.val P.val (hs f.val f.property)).trans
        (hN f.val f.property))⟩
  have hinj : Function.Injective code := by
    intro f g he
    have hp : ∀ P ∈ T, factorMultiplicity K f.val P = factorMultiplicity K g.val P := by
      intro P hP
      exact congrArg Fin.val (congrFun he ⟨P,hP⟩)
    have h1 := monic_power_box_product K f.val (hs _ f.property) T (ht _ f.property)
    have h2 := monic_power_box_product K g.val (hs _ g.property) T (ht _ g.property)
    apply Subtype.ext
    calc
      f.val = ∏ P ∈ T, P^factorMultiplicity K f.val P := h1.symm
      _ = ∏ P ∈ T, P^factorMultiplicity K g.val P := by
        apply Finset.prod_congr rfl
        intro P hP
        rw [hp P hP]
      _ = g.val := h2
  let w : (↥T → Fin (N+1)) → ℝ :=
    fun a => ∏ P : ↥T, |hPowerWeight K h P.val t (a P).val|
  have hweight : ∀ f : ↥s, |eulerHWeight K h f.val*t^f.val.natDegree| = w (code f) := by
    intro f
    rw [hWeight_box_product K h f.val (hs _ f.property) T (ht _ f.property) hT t,
      Finset.abs_prod]
    change _ = ∏ P : ↥T, |hPowerWeight K h P.val t (factorMultiplicity K f.val P.val)|
    rw [← Finset.prod_attach T]
    rfl
  calc
    _ = ∑ f : ↥s, |eulerHWeight K h f.val*t^f.val.natDegree| := by
      rw [← Finset.sum_attach s]
      rfl
    _ = ∑ f : ↥s, w (code f) := by simp_rw [hweight]
    _ = (Finset.univ.image code).sum w := by
      rw [Finset.sum_image hinj.injOn]
    _ ≤ ∑ a : ↥T → Fin (N+1), w a :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun a _ _ => Finset.prod_nonneg (fun P _ => abs_nonneg _))
    _ = ∏ P : ↥T, ∑ e : Fin (N+1), |hPowerWeight K h P.val t e.val| :=
      (Fintype.prod_sum (fun (P : ↥T) (e : Fin (N+1)) =>
        |hPowerWeight K h P.val t e.val|)).symm
    _ = ∏ P : ↥T, ∑ e ∈ Finset.range (N+1), |hPowerWeight K h P.val t e| := by
      apply Finset.prod_congr rfl
      intro P _
      exact Fin.sum_univ_eq_sum_range (fun e : ℕ => |hPowerWeight K h P.val t e|) (N+1)
    _ = _ := by
      change (∏ P ∈ T.attach, ∑ e ∈ Finset.range (N+1), |hPowerWeight K h P.val t e|) = _
      exact Finset.prod_attach T (fun P : Polynomial K =>
        ∑ e ∈ Finset.range (N+1), |hPowerWeight K h P t e|)

theorem local_hWeight_abs_regular (h P : Polynomial K) (hP : Irreducible P)
    (hd : ¬ P ∣ h) (hq : 2 ≤ fieldSize K) :
    |1+eulerStep K h P| ≤ 2/primeNorm K P := by
  unfold eulerStep
  rw [if_neg hd]
  let Q := primeNorm K P
  have hQ : 2 ≤ Q := hq.trans (primeNorm_ge_q K P hP)
  have hQ0 : 0 < Q := by linarith
  have hQ1 : 0 < Q-1 := by linarith
  change |1+ -Q/(Q-1)| ≤ 2/Q
  have he : 1+ -Q/(Q-1) = -(1/(Q-1)) := by field_simp <;> ring
  rw [he,abs_neg,abs_of_nonneg (by positivity)]
  exact (div_le_div_iff₀ hQ1 hQ0).mpr (by linarith)

theorem finite_hWeight_local (h P : Polynomial K) (hP : Irreducible P)
    (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1/2) (hq : 2 ≤ fieldSize K)
    (N : ℕ) :
    (∑ e ∈ Finset.range (N+1), |hPowerWeight K h P t e|) ≤
      (if P ∣ h then 2 else 1) * Real.exp (4*(t/fieldSize K)^P.natDegree) := by
  classical
  let v := t^P.natDegree
  have hv : 0 ≤ v := pow_nonneg ht _
  have hv' : v ≤ 1/2 := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hP.natDegree_pos
    dsimp [v]
    rw [hk,pow_add,pow_one]
    calc
      _ ≤ t*1 := mul_le_mul_of_nonneg_left (pow_le_one₀ ht (by linarith)) ht
      _ ≤ _ := by simpa using ht'
  have hv1 : v < 1 := by linarith
  have hsum : (∑ e ∈ Finset.range N,v^(e+1)) ≤ 2*v := by
    simp only [pow_succ',← Finset.mul_sum]
    have he : (∑ e ∈ Finset.range N,v^e) ≤ (1-v)⁻¹ := by
      rw [← tsum_geometric_of_lt_one hv hv1]
      exact (summable_geometric_of_lt_one hv hv1).sum_le_tsum _ (fun _ _ => pow_nonneg hv _)
    have htwo : (1-v)⁻¹ ≤ 2 := by
      rw [← one_div]
      exact (div_le_iff₀ (by linarith)).mpr (by linarith)
    simpa only [mul_comm v 2] using mul_le_mul_of_nonneg_left (he.trans htwo) hv
  have he : (∑ e ∈ Finset.range (N+1), |hPowerWeight K h P t e|) =
      1+|1+eulerStep K h P| * (∑ e ∈ Finset.range N,v^(e+1)) := by
    rw [Finset.sum_range_succ',hPowerWeight_zero,abs_one,add_comm]
    rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro e _
    rw [hPowerWeight_succ,abs_mul,abs_of_nonneg (pow_nonneg hv _)]
  rw [he]
  have hq0 : 0 < fieldSize K := by linarith
  have hx : 0 ≤ 4*(t/fieldSize K)^P.natDegree := by positivity
  have hexp : 1 ≤ Real.exp (4*(t/fieldSize K)^P.natDegree) := Real.one_le_exp hx
  by_cases hd : P ∣ h
  · rw [if_pos hd]
    have hstep : eulerStep K h P=0 := by simp [eulerStep,hd]
    rw [hstep,add_zero,abs_one,one_mul]
    linarith
  · rw [if_neg hd,one_mul]
    have hregular := local_hWeight_abs_regular K h P hP hd hq
    have hnon : 0 ≤ (∑ e ∈ Finset.range N,v^(e+1)) :=
      Finset.sum_nonneg (fun _ _ => pow_nonneg hv _)
    have hprod := mul_le_mul hregular hsum hnon (div_nonneg (by norm_num : (0:ℝ) ≤ 2) (by have := primeNorm_ge_q K P hP; linarith))
    have hscale : (2/primeNorm K P)*(2*v)=4*(t/fieldSize K)^P.natDegree := by
      unfold primeNorm
      dsimp [v]
      rw [div_pow]
      ring
    rw [hscale] at hprod
    exact (add_le_add_right hprod 1).trans (by
      simpa [add_comm] using Real.add_one_le_exp (4*(t/fieldSize K)^P.natDegree))

/-- Uniform absolute mass of regularized coefficients at any inverse
radius t <= 1/2. The finite set is arbitrary, so this also proves
absolute convergence over all monics. -/
theorem hWeight_finite_uniform (h : Polynomial K) (hh : h ≠ 0)
    (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1/2) (hq : 2 ≤ fieldSize K)
    (s : Finset (Polynomial K)) (hs : ∀ f ∈ s, f.Monic) :
    (∑ f ∈ s, |eulerHWeight K h f*t^f.natDegree|) ≤
      (2 : ℝ)^(primeDivisors K h).card *
        Real.exp (4*∑' P, monicDecay K (t/fieldSize K) P) := by
  classical
  let T := s.biUnion (primeDivisors K)
  let N := s.sup Polynomial.natDegree
  have hT : ∀ P ∈ T, P.Monic ∧ Irreducible P := by
    intro P hp
    obtain ⟨f,_,hf⟩ := Finset.mem_biUnion.mp hp
    have h := primeDivisor_properties K f P hf
    exact ⟨h.1,h.2.1⟩
  have hbox := finite_hWeight_box K h s T hs
    (fun f hf P hp => Finset.mem_biUnion.mpr ⟨f,hf,hp⟩)
    (fun P hp => (hT P hp).1) N (fun f hf => Finset.le_sup hf) t
  have hq0 : 0 < fieldSize K := by linarith
  have hsum := monicDecay_summable K (t/fieldSize K) (by positivity)
    (by rw [mul_div_cancel₀ _ hq0.ne']; linarith)
  let a : Polynomial K → ℝ := fun P => if P ∣ h then 2 else 1
  let b : Polynomial K → ℝ := fun P => 4*monicDecay K (t/fieldSize K) P
  have hle : ∀ P ∈ T, (∑ e ∈ Finset.range (N+1), |hPowerWeight K h P t e|) ≤ a P*Real.exp (b P) := by
    intro P hp
    have h := finite_hWeight_local K h P (hT P hp).2 t ht ht' hq N
    simpa [a,b,monicDecay,(hT P hp).1] using h
  have hprod : (∏ P ∈ T, a P) ≤ (2 : ℝ)^(primeDivisors K h).card := by
    unfold a
    rw [← Finset.prod_filter,Finset.prod_const]
    have hsub : T.filter (fun P => P ∣ h) ⊆ primeDivisors K h := by
      intro P hp
      have hP := Finset.mem_filter.mp hp
      exact (primeDivisor_mem_iff K P h hh (hT P hP.1).1 (hT P hP.1).2).mpr hP.2
    exact pow_le_pow_right₀ (by norm_num) (Finset.card_le_card hsub)
  have hbsum : T.sum b ≤ 4*∑' P,monicDecay K (t/fieldSize K) P := by
    unfold b
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hsum.sum_le_tsum _ (fun P _ => by
      unfold monicDecay; split_ifs <;> positivity)) (by norm_num)
  calc
    _ ≤ ∏ P ∈ T, ∑ e ∈ Finset.range (N+1), |hPowerWeight K h P t e| := hbox
    _ ≤ ∏ P ∈ T, a P*Real.exp (b P) :=
      Finset.prod_le_prod₀ (fun P _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)) hle
    _ = (∏ P ∈ T,a P)*Real.exp (T.sum b) := by
      rw [Finset.prod_mul_distrib,Real.exp_sum]
    _ ≤ _ := mul_le_mul hprod (Real.exp_le_exp.mpr hbsum) (Real.exp_pos _).le (by positivity)

#print axioms multiplicity_zero_of_not_mem
#print axioms multiplicity_le_degree
#print axioms monic_power_box_product
#print axioms hPowerWeight_zero
#print axioms hPowerWeight_succ
#print axioms hWeight_box_product
#print axioms finite_hWeight_box
#print axioms local_hWeight_abs_regular
#print axioms finite_hWeight_local
#print axioms hWeight_finite_uniform
end
end TwinGoldFqt
