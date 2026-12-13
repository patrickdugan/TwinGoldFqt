import TwinGoldFqt.MeanTail

/-! The affine Diophantine parametrization used in both long-divisor
cases. The degree-j C variable has one unique degree-(j-k) W variable.
The secondary Z variable is then forced by Q Z - B C = h. -/
namespace TwinGoldFqt
noncomputable section
attribute [local instance] Classical.propDecidable
variable (K : Type*) [Field K] [Fintype K]

theorem long_base_solution (B Q h : Polynomial K) (hm : Q.Monic)
    (hc : IsCoprime B Q) :
    ∃ u v : Polynomial K, u ∈ residues K Q.natDegree ∧ Q*v-B*u=h := by
  obtain ⟨x,y,hxy⟩ := hc
  let u := (-h*x) %ₘ Q
  have hu := residue_remainder_mem K Q (-h*x) hm
  have hd := remainder_congr K Q (-h*x) hm
  obtain ⟨w,hw⟩ := hd
  refine ⟨u,h*y-B*w,hu,?_⟩
  change -h*x-u=Q*w at hw
  linear_combination h*hxy + B*hw

theorem long_affine_cancel (B Q C Z u v h : Polynomial K)
    (hQ : Q ≠ 0) (hc : IsCoprime B Q)
    (h0 : Q*v-B*u=h) (h1 : Q*Z-B*C=h) :
    ∃! W : Polynomial K, C=u+Q*W ∧ Z=v+B*W := by
  obtain ⟨x,y,hxy⟩ := hc
  let W := x*(Z-v)+y*(C-u)
  have hd : Q*(Z-v)=B*(C-u) := by linear_combination h1-h0
  have hC : C=u+Q*W := by
    dsimp [W]
    linear_combination -(C-u)*hxy-x*hd
  have hZ : Z=v+B*W := by
    dsimp [W]
    linear_combination -(Z-v)*hxy+y*hd
  refine ⟨W,⟨hC,hZ⟩,?_⟩
  intro W' hW
  apply mul_left_cancel₀ hQ
  linear_combination hC-hW.1

/-- Actual degree restrictions, with the constant-Q edge case allowed. -/
theorem residue_degree_lt_of_lt (k j : ℕ) (u : Polynomial K)
    (hu : u ∈ residues K k) (hkj : k < j) : u.natDegree < j := by
  have hdeg : u.degree < (k : WithBot ℕ) :=
    (Polynomial.degree_lt_iff_coeff_zero u k).mpr ((mem_residues_iff K k u).mp hu)
  by_cases hz : u=0
  · simp [hz]; omega
  · rw [Polynomial.degree_eq_natDegree hz] at hdeg
    have hk : u.natDegree < k := by exact_mod_cast hdeg
    omega

theorem long_affine_monic (j k : ℕ) (Q u W : Polynomial K)
    (hQ : Q ∈ monics K k) (hu : u ∈ residues K k)
    (hkj : k < j) (hW : W ∈ monics K (j-k)) :
    u+Q*W ∈ monics K j := by
  have hm := monic_mul_mem K k (j-k) Q W hQ hW
  rw [Nat.add_sub_of_le hkj.le] at hm
  simpa only [add_comm] using monic_shift K j (Q*W) u hm
    (residue_degree_lt_of_lt K k j u hu hkj)

theorem long_affine_monic_inverse (j k : ℕ) (Q u W C : Polynomial K)
    (hQ : Q ∈ monics K k) (hu : u ∈ residues K k)
    (hkj : k < j) (hC : C ∈ monics K j)
    (he : C=u+Q*W) :
    W ∈ monics K (j-k) := by
  have hm := monic_shift_back K j C u hC (residue_degree_lt_of_lt K k j u hu hkj)
  obtain ⟨hq,hdeg⟩ := (mem_monics_iff K k Q).mp hQ
  have h := monic_factor_mem K j (C-u) Q W hm hq (by linear_combination he)
  rwa [hdeg] at h

/-- For a fixed coprime B,Q, the exact C-congruence sum becomes a
degree-(j-k) W sum. Further coprimality filters and Möbius weights
can be encoded in w without changing the bijection. -/
theorem long_congruence_reindex (j k : ℕ) (B Q h u v : Polynomial K)
    (hQ : Q ∈ monics K k) (hu : u ∈ residues K k)
    (hc : IsCoprime B Q) (hkj : k < j)
    (h0 : Q*v-B*u=h) (w : Polynomial K → ℝ) :
    ((monics K j).filter (fun C => Q ∣ h+B*C)).sum w =
      (monics K (j-k)).sum (fun W => w (u+Q*W)) := by
  classical
  have hq := ((mem_monics_iff K k Q).mp hQ).1.ne_zero
  symm
  apply Finset.sum_bij (fun W _ => u+Q*W)
  · intro W hW
    refine Finset.mem_filter.mpr ⟨long_affine_monic K j k Q u W hQ hu hkj hW,?_⟩
    exact ⟨v+B*W,by linear_combination -h0⟩
  · intro W _ W' _ he
    exact mul_left_cancel₀ hq (add_left_cancel he)
  · intro C hC
    obtain ⟨hm,hd⟩ := Finset.mem_filter.mp hC
    obtain ⟨Z,hZ⟩ := hd
    have h1 : Q*Z-B*C=h := by linear_combination -hZ
    obtain ⟨W,hW,_⟩ := long_affine_cancel K B Q C Z u v h hq hc h0 h1
    exact ⟨W,long_affine_monic_inverse K j k Q u W C hQ hu hkj hm hW.1,hW.1.symm⟩
  · intros
    rfl

#print axioms long_base_solution
#print axioms long_affine_cancel
#print axioms residue_degree_lt_of_lt
#print axioms long_affine_monic
#print axioms long_affine_monic_inverse
#print axioms long_congruence_reindex
end
end TwinGoldFqt
