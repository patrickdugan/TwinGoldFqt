import TwinGoldFqt.EulerDecay

/-! The signed finite Euler box, including its exact image and a
quantitative tail estimate. This supplies the algebraic half of the
identification of the cumulative coefficient sum with the singular
series; no infinite product identification is assumed. -/
namespace TwinGoldFqt
open UniqueFactorizationMonoid
noncomputable section
attribute [local instance] Classical.propDecidable
variable (K : Type*) [Field K] [Fintype K]

theorem normalizedFactors_prime_powers {ι : Type*} (s : Finset ι)
    (p : ι → Polynomial K) (e : ι → ℕ)
    (hs : ∀ i ∈ s, (p i).Monic ∧ Irreducible (p i)) :
    normalizedFactors (∏ i ∈ s, p i ^ e i) =
      ∑ i ∈ s, Multiset.replicate (e i) (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hp := hs i (Finset.mem_insert_self _ _)
    have ht : ∀ j ∈ s, (p j).Monic ∧ Irreducible (p j) :=
      fun j hj => hs j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi,Finset.sum_insert hi,
      normalizedFactors_mul (pow_ne_zero _ hp.2.ne_zero)
        (Finset.prod_ne_zero_iff.mpr (fun j hj => pow_ne_zero _ (ht j hj).2.ne_zero)),
      hp.2.normalizedFactors_pow,hp.1.normalize_eq_self,ih ht]

def eulerBoxPolynomial (T : Finset (Polynomial K)) (N : ℕ)
    (a : ↥T → Fin (N+1)) : Polynomial K :=
  ∏ P : ↥T, P.val ^ (a P).val

def eulerBoxPolys (T : Finset (Polynomial K)) (N : ℕ) : Finset (Polynomial K) := by
  classical
  exact Finset.univ.image (eulerBoxPolynomial K T N)

theorem eulerBox_monic (T : Finset (Polynomial K)) (N : ℕ)
    (hT : ∀ P ∈ T, P.Monic) (a : ↥T → Fin (N+1)) :
    (eulerBoxPolynomial K T N a).Monic := by
  unfold eulerBoxPolynomial
  exact Polynomial.monic_prod_of_monic _ _ (fun P _ => (hT P.val P.property).pow _)

theorem eulerBox_factors (T : Finset (Polynomial K)) (N : ℕ)
    (hT : ∀ P ∈ T, P.Monic ∧ Irreducible P) (a : ↥T → Fin (N+1)) :
    normalizedFactors (eulerBoxPolynomial K T N a) =
      ∑ P : ↥T, Multiset.replicate (a P).val P.val := by
  unfold eulerBoxPolynomial
  exact normalizedFactors_prime_powers K Finset.univ (fun P : ↥T => P.val)
    (fun P => (a P).val) (fun P _ => hT P.val P.property)

theorem eulerBox_count (T : Finset (Polynomial K)) (N : ℕ)
    (hT : ∀ P ∈ T, P.Monic ∧ Irreducible P) (a : ↥T → Fin (N+1))
    (P : ↥T) :
    factorMultiplicity K (eulerBoxPolynomial K T N a) P.val = (a P).val := by
  classical
  unfold factorMultiplicity
  rw [eulerBox_factors K T N hT a,Multiset.count_sum']
  rw [Finset.sum_eq_single P]
  · simp
  · intro Q _ hQP
    have hne : Q.val ≠ P.val := fun he => hQP (Subtype.ext he)
    simp [Multiset.count_replicate,hne,Ne.symm hne]
  · simp

theorem eulerBox_injective (T : Finset (Polynomial K)) (N : ℕ)
    (hT : ∀ P ∈ T, P.Monic ∧ Irreducible P) :
    Function.Injective (eulerBoxPolynomial K T N) := by
  intro a b hab
  funext P
  apply Fin.ext
  rw [← eulerBox_count K T N hT a P,← eulerBox_count K T N hT b P,hab]

theorem eulerBox_support (T : Finset (Polynomial K)) (N : ℕ)
    (hT : ∀ P ∈ T, P.Monic ∧ Irreducible P) (a : ↥T → Fin (N+1)) :
    primeDivisors K (eulerBoxPolynomial K T N a) ⊆ T := by
  classical
  intro P hP
  by_contra hn
  have hc : factorMultiplicity K (eulerBoxPolynomial K T N a) P = 0 := by
    unfold factorMultiplicity
    rw [eulerBox_factors K T N hT a,Multiset.count_sum']
    apply Finset.sum_eq_zero
    intro Q _
    have hne : Q.val ≠ P := fun he => hn (he ▸ Q.property)
    simp [Multiset.count_replicate,hne,Ne.symm hne]
  have hm := eulerBox_monic K T N (fun Q hQ => (hT Q hQ).1) a
  have hp := primeDivisor_properties K (eulerBoxPolynomial K T N a) P hP
  have hpos := (multiplicity_positive_iff K (eulerBoxPolynomial K T N a) P
    hm.ne_zero hp.1 hp.2.1).mpr hp.2.2
  omega

theorem eulerBox_member_monic (T : Finset (Polynomial K)) (N : ℕ)
    (hT : ∀ P ∈ T, P.Monic) (f : Polynomial K) (hf : f ∈ eulerBoxPolys K T N) :
    f.Monic := by
  classical
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hf
  exact eulerBox_monic K T N hT a

/-- Signed equality, not just the absolute box majorant. Every
independent exponent vector is realized by a unique monic polynomial. -/
theorem eulerBox_sum_exact (h : Polynomial K) (T : Finset (Polynomial K)) (N : ℕ)
    (hT : ∀ P ∈ T, P.Monic ∧ Irreducible P) (t : ℝ) :
    (∑ f ∈ eulerBoxPolys K T N,eulerHWeight K h f*t^f.natDegree) =
      ∏ P ∈ T, ∑ e ∈ Finset.range (N+1), hPowerWeight K h P t e := by
  classical
  have hm : ∀ P ∈ T, P.Monic := fun P hP => (hT P hP).1
  have he : ∀ a : ↥T → Fin (N+1),
      eulerHWeight K h (eulerBoxPolynomial K T N a) *
        t^(eulerBoxPolynomial K T N a).natDegree =
        ∏ P : ↥T, hPowerWeight K h P.val t (a P).val := by
    intro a
    calc
      _ = ∏ P ∈ T, hPowerWeight K h P t
          (factorMultiplicity K (eulerBoxPolynomial K T N a) P) :=
        hWeight_box_product K h _ (eulerBox_monic K T N hm a) T
          (eulerBox_support K T N hT a) hm t
      _ = ∏ P : ↥T, hPowerWeight K h P.val t
          (factorMultiplicity K (eulerBoxPolynomial K T N a) P.val) :=
        (Finset.prod_coe_sort T _).symm
      _ = _ := by
        apply Finset.prod_congr rfl
        intro P _
        rw [eulerBox_count K T N hT a P]
  unfold eulerBoxPolys
  rw [Finset.sum_image (eulerBox_injective K T N hT).injOn]
  simp_rw [he]
  calc
    _ = ∏ P : ↥T, ∑ e : Fin (N+1), hPowerWeight K h P.val t e.val :=
      (Fintype.prod_sum (fun (P : ↥T) (e : Fin (N+1)) =>
        hPowerWeight K h P.val t e.val)).symm
    _ = ∏ P : ↥T, ∑ e ∈ Finset.range (N+1), hPowerWeight K h P.val t e := by
      apply Finset.prod_congr rfl
      intro P _
      exact Fin.sum_univ_eq_sum_range (fun e : ℕ => hPowerWeight K h P.val t e) (N+1)
    _ = _ := by
      change (∏ P ∈ T.attach, ∑ e ∈ Finset.range (N+1), hPowerWeight K h P.val t e) = _
      exact Finset.prod_attach T (fun P : Polynomial K =>
        ∑ e ∈ Finset.range (N+1), hPowerWeight K h P t e)

/-- A box covering all primes through M and all exponents through N
contains every monic of degree at most M, provided M <= N. -/
theorem euler_low_degree_subset_box (T : Finset (Polynomial K)) (M N : ℕ)
    (hMN : M ≤ N)
    (hcover : ∀ P : Polynomial K, P.Monic → Irreducible P → P.natDegree ≤ M → P ∈ T) :
    smallMonics K (M+1) ⊆ eulerBoxPolys K T N := by
  classical
  intro f hf
  obtain ⟨j,hj,hfj⟩ := Finset.mem_biUnion.mp hf
  obtain ⟨hm,hd⟩ := (mem_monics_iff K j f).mp hfj
  have hdeg : f.natDegree ≤ M := by
    have := Finset.mem_range.mp hj
    omega
  have hsub : primeDivisors K f ⊆ T := by
    intro P hP
    have hp := primeDivisor_properties K f P hP
    exact hcover P hp.1 hp.2.1
      ((Polynomial.natDegree_le_of_dvd hp.2.2 hm.ne_zero).trans hdeg)
  let a : ↥T → Fin (N+1) := fun P =>
    ⟨factorMultiplicity K f P.val,Nat.lt_succ_of_le
      ((multiplicity_le_degree K f P.val hm).trans (hdeg.trans hMN))⟩
  apply Finset.mem_image.mpr
  refine ⟨a,Finset.mem_univ _,?_⟩
  change (∏ P : ↥T, P.val^factorMultiplicity K f P.val) = f
  calc
    _ = ∏ P ∈ T, P^factorMultiplicity K f P := by
      change (∏ P ∈ T.attach, P.val^factorMultiplicity K f P.val) = _
      exact Finset.prod_attach T (fun P : Polynomial K => P^factorMultiplicity K f P)
    _ = _ := monic_power_box_product K f hm T hsub

theorem eulerHCoeff_signed_degree (h : Polynomial K) (j : ℕ) :
    (∑ f ∈ monics K j,eulerHWeight K h f*(fieldSize K)⁻¹^f.natDegree) =
      eulerHCoeff K h j := by
  have hq : 0 < fieldSize K := by have := fieldSize_gt_one K; linarith
  calc
    _ = (monics K j).sum (fun f => eulerHWeight K h f*(fieldSize K)⁻¹^j) := by
      apply Finset.sum_congr rfl
      intro f hf
      rw [((mem_monics_iff K j f).mp hf).2]
    _ = (fieldSize K^j*eulerHCoeff K h j)*(fieldSize K)⁻¹^j := by
      rw [← Finset.sum_mul,← eulerHCoeff_arithmetic K h j]
    _ = (fieldSize K*(fieldSize K)⁻¹)^j*eulerHCoeff K h j := by rw [mul_pow]; ring
    _ = _ := by rw [mul_inv_cancel₀ hq.ne',one_pow,one_mul]

theorem eulerHCoeff_signed_partial (h : Polynomial K) (M : ℕ) :
    (∑ f ∈ smallMonics K (M+1),eulerHWeight K h f*(fieldSize K)⁻¹^f.natDegree) =
      ∑ j ∈ Finset.range (M+1),eulerHCoeff K h j := by
  classical
  have hd : Set.PairwiseDisjoint (↑(Finset.range (M+1)) : Set ℕ) (monics K) := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro f hfi hfj
    exact hij (((mem_monics_iff K i f).mp hfi).2.symm.trans
      ((mem_monics_iff K j f).mp hfj).2)
  unfold smallMonics
  rw [Finset.sum_biUnion hd]
  apply Finset.sum_congr rfl
  intro j _
  exact eulerHCoeff_signed_degree K h j

/-- Uniform truncation comparison. M controls the degree tail while N
can tend to infinity independently for a fixed finite prime set T. -/
theorem eulerBox_tail (h : Polynomial K) (hh : h ≠ 0) (hq : 4 ≤ fieldSize K)
    (T : Finset (Polynomial K)) (M N : ℕ) (hMN : M ≤ N)
    (hT : ∀ P ∈ T, P.Monic ∧ Irreducible P)
    (hcover : ∀ P : Polynomial K, P.Monic → Irreducible P → P.natDegree ≤ M → P ∈ T) :
    |(∑ f ∈ eulerBoxPolys K T N,eulerHWeight K h f*(fieldSize K)⁻¹^f.natDegree) -
        (∑ j ∈ Finset.range (M+1),eulerHCoeff K h j)| ≤
      (eulerMassConst K*(2:ℝ)^(primeDivisors K h).card)*(eulerDecayRate K)^(M+1) := by
  classical
  let S := eulerBoxPolys K T N
  let L := smallMonics K (M+1)
  let t := eulerDecayRate K
  let w : Polynomial K → ℝ := fun f => eulerHWeight K h f*(fieldSize K)⁻¹^f.natDegree
  have ht : 0 ≤ t := (eulerDecayRate_pos K).le
  have ht1 : t ≤ 1 := (eulerDecayRate_le_half K hq).trans (by norm_num)
  have hq0 : 0 < fieldSize K := by linarith
  have hc : fieldSize K*t*t=1 := eulerDecayRate_cancel K
  have ht2 : (fieldSize K)⁻¹=t*t := by
    calc
      _ = (fieldSize K*t*t)*(fieldSize K)⁻¹ := by rw [hc,one_mul]
      _ = _ := by field_simp [hq0.ne'] <;> ring
  have hsub : L ⊆ S := euler_low_degree_subset_box K T M N hMN hcover
  have hm : ∀ f ∈ S, f.Monic := fun f hf =>
    eulerBox_member_monic K T N (fun P hP => (hT P hP).1) f hf
  have hdeg : ∀ f ∈ S\L, M+1 ≤ f.natDegree := by
    intro f hf
    obtain ⟨hs,hl⟩ := Finset.mem_sdiff.mp hf
    by_contra! hn
    apply hl
    exact Finset.mem_biUnion.mpr ⟨f.natDegree,Finset.mem_range.mpr hn,
      (mem_monics_iff K _ _).mpr ⟨hm f hs,rfl⟩⟩
  have hpoint : ∀ f ∈ S\L, |w f| ≤ |eulerHWeight K h f*t^f.natDegree| * t^(M+1) := by
    intro f hf
    have hp : t^f.natDegree ≤ t^(M+1) := by
      obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (hdeg f hf)
      rw [hk,pow_add]
      exact (mul_le_mul_of_nonneg_left (pow_le_one₀ ht ht1) (pow_nonneg ht _)).trans_eq (mul_one _)
    dsimp [w]
    rw [ht2,mul_pow,← mul_assoc,abs_mul,abs_of_nonneg (pow_nonneg ht _)]
    exact mul_le_mul_of_nonneg_left hp (abs_nonneg _)
  have hsplit : (∑ f ∈ S\L,w f)+(∑ f ∈ L,w f)=∑ f ∈ S,w f :=
    Finset.sum_sdiff hsub
  have he : (∑ f ∈ S,w f)-(∑ f ∈ L,w f)=∑ f ∈ S\L,w f := by linarith
  have hb := hWeight_finite_uniform K h hh t ht (eulerDecayRate_le_half K hq)
    (by linarith) (S\L) (fun f hf => hm f (Finset.mem_sdiff.mp hf).1)
  change |(∑ f ∈ S,w f)-(∑ j ∈ Finset.range (M+1),eulerHCoeff K h j)| ≤ _
  rw [← eulerHCoeff_signed_partial K h M]
  change |(∑ f ∈ S,w f)-(∑ f ∈ L,w f)| ≤ _
  rw [he]
  calc
    _ ≤ ∑ f ∈ S\L, |w f| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ f ∈ S\L, |eulerHWeight K h f*t^f.natDegree| * t^(M+1) :=
      Finset.sum_le_sum hpoint
    _ = (∑ f ∈ S\L, |eulerHWeight K h f*t^f.natDegree|)*t^(M+1) := by
      rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by simpa only [eulerMassConst,t,mul_comm] using hb)
      (pow_nonneg ht _)

#print axioms normalizedFactors_prime_powers
#print axioms eulerBox_monic
#print axioms eulerBox_factors
#print axioms eulerBox_count
#print axioms eulerBox_injective
#print axioms eulerBox_support
#print axioms eulerBox_member_monic
#print axioms eulerBox_sum_exact
#print axioms euler_low_degree_subset_box
#print axioms eulerHCoeff_signed_degree
#print axioms eulerHCoeff_signed_partial
#print axioms eulerBox_tail
end
end TwinGoldFqt
