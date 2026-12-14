import TwinGoldFqt.TotientCRT
import TwinGoldFqt.EulerTail

/-!
An elementary arithmetic construction of the H_h coefficients.
Write H_j = sum_{i<=j} a_i. By monic divisor convolution, H_j is
q^{-j} times a sum of a multiplicative weight over actual monics.
This avoids assuming the formal infinite Euler product identity.
-/
namespace TwinGoldFqt
noncomputable section
attribute [local instance] Classical.propDecidable
variable (K : Type*) [Field K] [Fintype K]

def eulerStep (h P : Polynomial K) : ℝ :=
  if P ∣ h then 0 else -primeNorm K P/(primeNorm K P-1)

def eulerDivisorWeight (h C : Polynomial K) : ℝ :=
  if IsCoprime C h then primeNorm K C*mobius K C/totient K C else 0

def eulerHWeight (h f : Polynomial K) : ℝ :=
  ∏ P ∈ primeDivisors K f, (1+eulerStep K h P)

def eulerHCoeff (h : Polynomial K) (j : ℕ) : ℝ :=
  (Finset.range (j+1)).sum (eulerCoeff K h)

theorem norm_product (s : Finset (Polynomial K))
    (hm : ∀ P ∈ s, P.Monic) :
    primeNorm K (∏ P ∈ s,P) = ∏ P ∈ s,primeNorm K P := by
  classical
  unfold primeNorm
  have hd : (∏ P ∈ s,P).natDegree = s.sum (fun P => P.natDegree) :=
    Polynomial.natDegree_prod_of_monic (s := s) (f := fun P => P) hm
  rw [hd]
  rw [Finset.prod_pow_eq_pow_sum]

theorem eulerDivisorWeight_prime_product (h : Polynomial K)
    (s : Finset (Polynomial K)) (hs : ∀ P ∈ s, P.Monic ∧ Irreducible P) :
    eulerDivisorWeight K h (∏ P ∈ s,P) = ∏ P ∈ s,eulerStep K h P := by
  classical
  let C := ∏ P ∈ s,P
  have hm : C.Monic := Polynomial.monic_prod_of_monic s _ (fun P hP => (hs P hP).1)
  have hsq : Squarefree C := squarefree_monic_prime_product K s
    (fun P hP => ⟨(hs P hP).1,(hs P hP).2.prime⟩)
  have hsp : primeDivisors K C = s := prime_product_support K s hs
  have hcop : IsCoprime C h ↔ ∀ P ∈ s, ¬ P ∣ h := by
    rw [isCoprime_comm,coprime_squarefree_iff K C h hm hsq,hsp]
  by_cases hc : IsCoprime C h
  · have hn := hcop.mp hc
    unfold eulerDivisorWeight
    change (if IsCoprime C h then primeNorm K C*mobius K C/totient K C else 0) = _
    rw [if_pos hc,squarefree_totient_product K C hm hsq,hsp]
    have hmu : mobius K C = (-1 : ℝ)^s.card := by
      unfold mobius
      rw [if_pos ⟨hm.ne_zero,hsq⟩,hsp]
    rw [hmu,norm_product K s (fun P hP => (hs P hP).1)]
    have he : (∏ P ∈ s,eulerStep K h P) =
        ∏ P ∈ s,((-1 : ℝ)*primeNorm K P)/(primeNorm K P-1) := by
      apply Finset.prod_congr rfl
      intro P hP
      simp [eulerStep,hn P hP]
    rw [he,Finset.prod_div_distrib,Finset.prod_mul_distrib,Finset.prod_const]
    ring
  · unfold eulerDivisorWeight
    change (if IsCoprime C h then _ else 0) = _
    rw [if_neg hc]
    obtain ⟨P,hP,hd⟩ : ∃ P ∈ s, P ∣ h := by
      by_contra! hn
      exact hc (hcop.mpr hn)
    symm
    exact Finset.prod_eq_zero hP (by simp [eulerStep,hd])

theorem eulerHWeight_divisor_sum (h f : Polynomial K) (hf : f ≠ 0) :
    (monicDivisors K f).sum (eulerDivisorWeight K h) = eulerHWeight K h f := by
  classical
  have hs : (squarefreeDivisors K f).sum (eulerDivisorWeight K h) =
      (monicDivisors K f).sum (eulerDivisorWeight K h) := by
    unfold squarefreeDivisors
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro C _
    by_cases hsq : Squarefree C
    · simp [hsq]
    · simp [hsq,eulerDivisorWeight,mobius]
  rw [← hs,squarefree_divisor_image K f hf,subsetProducts,Finset.sum_image]
  · unfold eulerHWeight
    rw [Finset.prod_one_add]
    apply Finset.sum_congr rfl
    intro t ht
    apply eulerDivisorWeight_prime_product
    intro P hP
    have hh := primeDivisor_properties K f P (Finset.mem_powerset.mp ht hP)
    exact ⟨hh.1,hh.2.1⟩
  · intro a ha b hb he
    have hpa : ∀ P ∈ a, P.Monic ∧ Irreducible P := fun P hP =>
      let hh := primeDivisor_properties K f P (Finset.mem_powerset.mp ha hP)
      ⟨hh.1,hh.2.1⟩
    have hpb : ∀ P ∈ b, P.Monic ∧ Irreducible P := fun P hP =>
      let hh := primeDivisor_properties K f P (Finset.mem_powerset.mp hb hP)
      ⟨hh.1,hh.2.1⟩
    dsimp only at he
    rw [← prime_product_support K a hpa,← prime_product_support K b hpb,he]

/-- The weighted divisor sum over degree j equals q^j times the
cumulative Euler coefficient. This is exactly H=A/(1-z). -/
theorem eulerHCoeff_arithmetic (h : Polynomial K) (j : ℕ) :
    fieldSize K^j*eulerHCoeff K h j = (monics K j).sum (eulerHWeight K h) := by
  classical
  have hconv := divisor_sum_reindex K j (eulerDivisorWeight K h) (fun _ => 1)
  have hl : (∑ f ∈ monics K j, (monicDivisors K f).sum (eulerDivisorWeight K h) * (1 : ℝ)) =
      (monics K j).sum (eulerHWeight K h) := by
    apply Finset.sum_congr rfl
    intro f hf
    rw [mul_one,eulerHWeight_divisor_sum K h f ((mem_monics_iff K j f).mp hf).1.ne_zero]
  have hr : (∑ i ∈ Finset.range (j+1), ∑ C ∈ monics K i,
        eulerDivisorWeight K h C * ∑ B ∈ monics K (j-i), (1 : ℝ)) =
      fieldSize K^j*eulerHCoeff K h j := by
    unfold eulerHCoeff
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hij : i ≤ j := by have := Finset.mem_range.mp hi; omega
    have hp : fieldSize K^i*fieldSize K^(j-i) = fieldSize K^j := by
      rw [← pow_add,Nat.add_sub_of_le hij]
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one,monics_card,Nat.cast_pow]
    change (∑ C ∈ monics K i, eulerDivisorWeight K h C * fieldSize K^(j-i)) = _
    unfold eulerCoeff coprimeMonics
    rw [Finset.sum_filter,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro C hC
    have hd := ((mem_monics_iff K i C).mp hC).2
    unfold eulerDivisorWeight primeNorm
    rw [hd]
    by_cases hc : IsCoprime C h
    · rw [if_pos hc,if_pos hc,← hp]
      ring
    · simp [hc]
  rw [hl,hr] at hconv
  exact hconv.symm

theorem eulerHCoeff_zero (h : Polynomial K) :
    eulerHCoeff K h 0 = eulerCoeff K h 0 := by
  simp [eulerHCoeff]

theorem eulerHCoeff_succ (h : Polynomial K) (j : ℕ) :
    eulerHCoeff K h (j+1) = eulerHCoeff K h j+eulerCoeff K h (j+1) := by
  unfold eulerHCoeff
  rw [Finset.sum_range_succ]

#print axioms norm_product
#print axioms eulerDivisorWeight_prime_product
#print axioms eulerHWeight_divisor_sum
#print axioms eulerHCoeff_arithmetic
#print axioms eulerHCoeff_zero
#print axioms eulerHCoeff_succ
end
end TwinGoldFqt
