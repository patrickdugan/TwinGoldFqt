import TwinGoldFqt.DerivativeNumerator

/-!
Local character sums and the zero-Wronskian exception of pp. 5–6.
The field of each local calculation is an arbitrary finite field of
odd characteristic. No estimate for these one- and two-root sums is
assumed. The geometric trace formula and the identification of actual
residue-field factors remain separate inputs.
-/
namespace TwinGoldFqt

noncomputable section

section Local
variable (L : Type*) [Field L] [Fintype L] [DecidableEq L]

theorem quadratic_abs_le_one (x : L) : |quadraticChar L x| ≤ 1 := by
  by_cases hx : x = 0
  · rw [hx, quadraticChar_zero]; norm_num
  · rcases quadraticChar_dichotomy hx with h | h <;> rw [h] <;> norm_num

/-- Affine reindexing works over every residue field, including
extension fields, without an enumeration of their elements. -/
def affineLocal (a c : L) (hc : c ≠ 0) : L ≃ L where
  toFun x := a + c*x
  invFun x := (x-a)/c
  left_inv x := by
    dsimp
    field_simp
    <;> ring
  right_inv x := by
    dsimp
    field_simp
    <;> ring

theorem single_character_sum (hL : ringChar L ≠ 2) (a : L) :
    (∑ x : L, quadraticChar L (x-a)) = 0 := by
  let e := affineLocal L a 1 one_ne_zero
  calc
    _ = ∑ x : L, quadraticChar L (e x-a) :=
      (e.sum_comp (fun x => quadraticChar L (x-a))).symm
    _ = ∑ x : L, quadraticChar L x := by
      apply Finset.sum_congr rfl
      intro x _
      change quadraticChar L (a + 1*x-a) = quadraticChar L x
      congr 1
      ring
    _ = _ := quadraticChar_sum_zero hL

/-- An even positive exponent at a second root deletes just that point. -/
def singlePunctured (a b x : L) : ℤ :=
  if x = b then 0 else quadraticChar L (x-a)

theorem single_punctured_sum (hL : ringChar L ≠ 2) (a b : L) :
    (∑ x : L, singlePunctured L a b x) = -quadraticChar L (b-a) := by
  classical
  have he : ∀ x : L, singlePunctured L a b x =
      quadraticChar L (x-a) - (if x = b then quadraticChar L (b-a) else 0) := by
    intro x
    by_cases h : x = b
    · subst x
      simp [singlePunctured]
    · simp [singlePunctured,h]
  simp_rw [he]
  rw [Finset.sum_sub_distrib,single_character_sum L hL a]
  simp

theorem single_punctured_abs (hL : ringChar L ≠ 2) (a b : L) :
    |∑ x : L, singlePunctured L a b x| ≤ 1 := by
  rw [single_punctured_sum L hL a b, abs_neg]
  exact quadratic_abs_le_one L _

/-- Jacobi's sum identity for the two distinct odd roots.
We reduce by an affine change of variables to the library Jacobi sum. -/
theorem two_character_sum (hL : ringChar L ≠ 2) (a b : L) (hab : a ≠ b) :
    (∑ x : L, quadraticChar L ((x-a)*(x-b))) = -1 := by
  let c := b-a
  have hc : c ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  let e := affineLocal L a c hc
  have hj : jacobiSum (quadraticChar L) (quadraticChar L) = -quadraticChar L (-1) := by
    have hh := jacobiSum_nontrivial_inv (quadraticChar_ne_one hL)
    rw [(quadraticChar_isQuadratic L).inv] at hh
    exact hh
  calc
    _ = ∑ x : L, quadraticChar L ((e x-a)*(e x-b)) :=
      (e.sum_comp (fun x => quadraticChar L ((x-a)*(x-b)))).symm
    _ = ∑ x : L, quadraticChar L (-1) *
          (quadraticChar L x * quadraticChar L (1-x)) := by
      apply Finset.sum_congr rfl
      intro x _
      have he : (e x-a)*(e x-b) = (-1 : L) * c^2 * (x*(1-x)) := by
        change (a+c*x-a)*(a+c*x-b) = _
        dsimp [c]
        ring
      rw [he,map_mul,map_mul,map_mul,quadraticChar_sq_one' hc,mul_one]
    _ = quadraticChar L (-1) * jacobiSum (quadraticChar L) (quadraticChar L) := by
      unfold jacobiSum
      rw [Finset.mul_sum]
    _ = -1 := by
      rw [hj]
      have hs := quadraticChar_sq_one (F := L) (show (-1 : L) ≠ 0 by simp)
      nlinarith

/-- Explicit parity reduction of a positive character exponent,
including the value zero at the puncture. -/
theorem character_positive_power (x : L) (e : ℕ) (he : 0 < e) :
    quadraticChar L x ^ e =
      if x = 0 then 0 else if e % 2 = 1 then quadraticChar L x else 1 := by
  by_cases hx : x = 0
  · rw [hx,quadraticChar_zero,zero_pow he.ne']
    simp
  · rw [if_neg hx, parity_power (quadraticChar L x) e]
    rw [← pow_mul, Nat.mul_comm, pow_mul, quadraticChar_sq_one hx, one_pow,mul_one]

/-- A pointwise factor with at most two roots. Positivity of both
exponents is essential because zero to the zeroth power is one. -/
theorem odd_even_local_sum (hL : ringChar L ≠ 2) (a b : L)
    (e f : ℕ) (he : e % 2 = 1) (hf : 0 < f) (hf2 : f % 2 = 0) :
    |∑ x : L, quadraticChar L (x-a)^e * quadraticChar L (x-b)^f| ≤ 1 := by
  have he0 : 0 < e := by omega
  have hpoint : ∀ x : L, quadraticChar L (x-a)^e * quadraticChar L (x-b)^f =
      singlePunctured L a b x := by
    intro x
    rw [character_positive_power L _ e he0, character_positive_power L _ f hf,he,hf2]
    by_cases ha : x = a <;> by_cases hb : x = b <;>
      simp [singlePunctured,ha,hb,sub_eq_zero,quadraticChar_zero]
  simp_rw [hpoint]
  exact single_punctured_abs L hL a b

theorem odd_odd_local_sum (hL : ringChar L ≠ 2) (a b : L) (hab : a ≠ b)
    (e f : ℕ) (he : e % 2 = 1) (hf : f % 2 = 1) :
    (∑ x : L, quadraticChar L (x-a)^e * quadraticChar L (x-b)^f) = -1 := by
  have he0 : 0 < e := by omega
  have hf0 : 0 < f := by omega
  have hpoint : ∀ x : L, quadraticChar L (x-a)^e * quadraticChar L (x-b)^f =
      quadraticChar L ((x-a)*(x-b)) := by
    intro x
    rw [character_positive_power L _ e he0,character_positive_power L _ f hf0,he,hf,map_mul]
    by_cases ha : x = a <;> by_cases hb : x = b <;>
      simp [ha,hb,sub_eq_zero,quadraticChar_zero]
  simp_rw [hpoint]
  exact two_character_sum L hL a b hab

/-- Normalize a complete sum bounded by one. This is the local
saving |P|^-1 used at a prime in the canonical parity support. -/
theorem normalized_complete_mean (u : L → ℤ)
    (h : |∑ x : L, u x| ≤ 1) :
    |((∑ x : L, u x) : ℝ) / (Fintype.card L : ℝ)| ≤
      1 / (Fintype.card L : ℝ) := by
  have hp : 0 < (Fintype.card L : ℝ) := by exact_mod_cast Fintype.card_pos
  have hc : |((∑ x : L, u x) : ℝ)| ≤ 1 := by exact_mod_cast h
  rw [abs_div,abs_of_pos hp]
  exact div_le_div_of_nonneg_right hc hp.le

end Local

variable (K : Type*) [Field K] [Fintype K]

/-- The Wronskian is constant on a derivative fiber. -/
theorem linear_family_wronskian (a B W : Polynomial K) :
    B * (a+B*W).derivative - B.derivative*(a+B*W) =
      B^2*W.derivative + B*a.derivative-B.derivative*a := by
  rw [Polynomial.derivative_add,Polynomial.derivative_mul]
  ring

/-- The paper's zero-D case vanishes identically, provided the
polynomial has positive degree and is coprime to its coefficient.
Finite fields are perfect; squarefree implies separable. -/
theorem zero_wronskian_mobius (f B : Polynomial K)
    (hf : 0 < f.natDegree) (hc : IsCoprime f B)
    (hD : B*f.derivative - B.derivative*f = 0) :
    mobius K f = 0 := by
  classical
  have hdiv : f ∣ B*f.derivative := by
    rw [sub_eq_zero.mp hD]
    exact dvd_mul_left _ _
  have hd : f ∣ f.derivative := hc.dvd_of_dvd_mul_left hdiv
  have hz : f.derivative = 0 := by
    by_contra h
    have hle := Polynomial.natDegree_le_of_dvd hd h
    have hlt := Polynomial.natDegree_derivative_lt (Nat.ne_of_gt hf)
    omega
  have hsf : ¬ Squarefree f := by
    intro hs
    have hsep := PerfectField.separable_iff_squarefree.mpr hs
    have hcop := (Polynomial.separable_def f).mp hsep
    rw [hz] at hcop
    have hu := isCoprime_zero_right.mp hcop
    have hu' := Polynomial.isUnit_iff_degree_eq_zero.mp hu
    have hzero := Polynomial.natDegree_eq_of_degree_eq_some hu'
    omega
  unfold mobius
  simp [hsf]

/-- The canonical part is the product over the ordinary odd factors. -/
theorem canonicalPart_degree_sum (H f : Polynomial K) :
    (canonicalPart K H f).natDegree =
      ∑ P ∈ ordinaryFactors K H f, P.natDegree := by
  classical
  unfold canonicalPart
  exact Polynomial.natDegree_prod_of_monic
    (s := ordinaryFactors K H f) (f := fun P => P)
    (fun P hP => (factorSupport_monic_prime K f P
      (oddFactors_subset K f (Finset.mem_filter.mp hP).1)).1)

/-- Multiply local normalized means, charging one inverse norm for
each ordinary odd prime of D1. The local-field realization and the
factorization of the full complete mean into these factors are inputs. -/
theorem canonical_mean_product_bound (H f : Polynomial K)
    (S : Finset (Polynomial K)) (m : Polynomial K → ℝ)
    (hq : 1 ≤ fieldSize K)
    (hsub : ordinaryFactors K H f ⊆ S)
    (hall : ∀ P ∈ S, |m P| ≤ 1)
    (hodd : ∀ P ∈ ordinaryFactors K H f,
      |m P| ≤ qpow (fieldSize K) (-(P.natDegree : ℝ))) :
    |∏ P ∈ S, m P| ≤ qpow (fieldSize K) (-((canonicalPart K H f).natDegree : ℝ)) := by
  classical
  let T := ordinaryFactors K H f
  let q := fieldSize K
  have hq0 : 0 < q := by dsimp [q]; linarith
  have hprod : ∀ U : Finset (Polynomial K),
      (∏ P ∈ U, qpow q (-(P.natDegree : ℝ))) =
        qpow q (-((∑ P ∈ U, P.natDegree : ℕ) : ℝ)) := by
    intro U
    induction U using Finset.induction_on with
    | empty => simp [qpow]
    | @insert P U hP ih =>
      rw [Finset.prod_insert hP,ih,Finset.sum_insert hP,Nat.cast_add,← qpow_add q _ _ hq0]
      congr 1
      ring
  rw [Finset.abs_prod]
  calc
    _ ≤ ∏ P ∈ S, if P ∈ T then qpow q (-(P.natDegree : ℝ)) else 1 := by
      apply Finset.prod_le_prod (fun P _ => abs_nonneg _)
      intro P hP
      by_cases hp : P ∈ T
      · rw [if_pos hp]
        exact hodd P hp
      · rw [if_neg hp]
        exact hall P hP
    _ = ∏ P ∈ T, qpow q (-(P.natDegree : ℝ)) := by
      rw [← Finset.prod_filter]
      have he : S.filter (fun P => P ∈ T) = T := by
        ext P
        simp only [Finset.mem_filter]
        exact ⟨fun h => h.2,fun h => ⟨hsub h,h⟩⟩
      rw [he]
    _ = _ := by rw [hprod,canonicalPart_degree_sum K H f]

/-- Charge a set of at most one puncture per character polynomial
and one extra per shift prime. This is a degree accounting lemma;
the actual local puncture classification is a separate input. -/
theorem puncture_degree_budget (D1 D2 h : Polynomial K)
    (h1 : D1 ≠ 0) (h2 : D2 ≠ 0) (hh : h ≠ 0)
    (S : Finset (Polynomial K)) (c : Polynomial K → ℕ)
    (hcover : ∀ P ∈ S, c P ≤
      (if P ∈ primeDivisors K D1 then 1 else 0) +
      (if P ∈ primeDivisors K D2 then 1 else 0) +
      (if P ∈ primeDivisors K h then 1 else 0)) :
    (∑ P ∈ S, c P * P.natDegree) ≤ D1.natDegree + D2.natDegree + h.natDegree := by
  classical
  have hb (g : Polynomial K) (hg : g ≠ 0) :
      (∑ P ∈ S, (if P ∈ primeDivisors K g then 1 else 0) * P.natDegree) ≤
        g.natDegree := by
    have he : (∑ P ∈ S, (if P ∈ primeDivisors K g then 1 else 0) * P.natDegree) =
        (S.filter (fun P => P ∈ primeDivisors K g)).sum (fun P => P.natDegree) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro P _
      split_ifs <;> simp
    rw [he]
    exact distinct_divisor_degree_bound K _ g hg
      (fun P hP => primeDivisor_properties K g P (Finset.mem_filter.mp hP).2)
  calc
    _ ≤ ∑ P ∈ S,
        ((if P ∈ primeDivisors K D1 then 1 else 0) +
        (if P ∈ primeDivisors K D2 then 1 else 0) +
        (if P ∈ primeDivisors K h then 1 else 0)) * P.natDegree :=
      Finset.sum_le_sum (fun P hP => Nat.mul_le_mul_right _ (hcover P hP))
    _ ≤ _ := by
      simp only [add_mul,Finset.sum_add_distrib]
      exact Nat.add_le_add (Nat.add_le_add (hb D1 h1) (hb D2 h2)) (hb h hh)

theorem conductor_bound_from_punctures (D1 D2 h : Polynomial K)
    (h1 : D1 ≠ 0) (h2 : D2 ≠ 0) (hh : h ≠ 0)
    (n : ℕ) (hdegree : D1.natDegree + D2.natDegree ≤ 2*n)
    (hshift : h.natDegree < n)
    (S : Finset (Polynomial K)) (c : Polynomial K → ℕ)
    (hcover : ∀ P ∈ S, c P ≤
      (if P ∈ primeDivisors K D1 then 1 else 0) +
      (if P ∈ primeDivisors K D2 then 1 else 0) +
      (if P ∈ primeDivisors K h then 1 else 0)) :
    (∑ P ∈ S, c P * P.natDegree) < 3*n := by
  have hb := puncture_degree_budget K D1 D2 h h1 h2 hh S c hcover
  omega

#print axioms quadratic_abs_le_one
#print axioms single_character_sum
#print axioms single_punctured_sum
#print axioms single_punctured_abs
#print axioms two_character_sum
#print axioms character_positive_power
#print axioms odd_even_local_sum
#print axioms odd_odd_local_sum
#print axioms normalized_complete_mean
#print axioms linear_family_wronskian
#print axioms zero_wronskian_mobius
#print axioms canonicalPart_degree_sum
#print axioms canonical_mean_product_bound
#print axioms puncture_degree_budget
#print axioms conductor_bound_from_punctures

end
end TwinGoldFqt
