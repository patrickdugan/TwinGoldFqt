import TwinGoldFqt.Absorption

/-!
Lemma 3, pp. 5–6: analytic tail bound. Use a fixed tilting
parameter z=1/R instead of t/M, so M=0 needs no separate case.
The exponential decay follows from e*x*R<1 with x=q^(-1/2).
-/

namespace TwinGoldFqt

noncomputable section

def binomialTail (M t : ℕ) (x : ℝ) : ℝ :=
  ((Finset.range (M + 1)).filter (fun i => t - 1 ≤ i)).sum
    (fun i => (M.choose i : ℝ) * x ^ i)

theorem binomialTilt (M t : ℕ) (x z : ℝ) (hx : 0 ≤ x)
    (hz : 0 < z) (hxz : x ≤ z) :
    binomialTail M t x ≤ (x / z) ^ (t - 1) * (1 + z) ^ M := by
  classical
  have hratio : 0 ≤ x / z := div_nonneg hx hz.le
  have hratio1 : x / z ≤ 1 := (div_le_iff₀ hz).2 (by simpa using hxz)
  have he (i : ℕ) : x ^ i = (x / z) ^ i * z ^ i := by
    rw [← mul_pow, div_mul_cancel₀ _ hz.ne']
  unfold binomialTail
  calc
    _ ≤ ((Finset.range (M + 1)).filter (fun i => t - 1 ≤ i)).sum
        (fun i => (x / z) ^ (t - 1) * ((M.choose i : ℝ) * z ^ i)) := by
      apply Finset.sum_le_sum
      intro i hi
      have h := (Finset.mem_filter.mp hi).2
      have hdec : (x / z) ^ i ≤ (x / z) ^ (t - 1) := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
        rw [hk, pow_add]
        calc
          _ ≤ (x / z) ^ (t - 1) * (1 : ℝ) ^ k :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hratio hratio1 k)
              (pow_nonneg hratio _)
          _ = _ := by simp
      rw [he]
      calc
        _ = (x / z) ^ i * ((M.choose i : ℝ) * z ^ i) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hdec (by positivity)
    _ ≤ (Finset.range (M + 1)).sum
        (fun i => (x / z) ^ (t - 1) * ((M.choose i : ℝ) * z ^ i)) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro i hi _
      positivity
    _ = _ := by
      rw [← Finset.mul_sum]
      congr 1
      rw [add_comm (1 : ℝ) z, add_pow]
      apply Finset.sum_congr rfl
      intro i hi
      rw [one_pow, mul_one, mul_comm]

theorem binomialTail_exp (M t : ℕ) (x R : ℝ) (hx : 0 < x)
    (hR : 0 < R) (ht : 1 ≤ t)
    (hsmall : x * R ≤ 1) (hM : (M : ℝ) ≤ R * (t : ℝ)) :
    binomialTail M t x ≤ (Real.exp 1 * x * R) ^ t / (x * R) := by
  let z : ℝ := 1 / R
  have hz : 0 < z := by dsimp [z]; positivity
  have hxz : x ≤ z := by
    dsimp [z]
    exact (le_div_iff₀ hR).2 hsmall
  have hratio : x / z = x * R := by dsimp [z]; field_simp
  have hMz : (M : ℝ) * z ≤ (t : ℝ) := by
    dsimp [z]
    calc
      _ = (M : ℝ) / R := by ring
      _ ≤ _ := (div_le_iff₀ hR).2 (by simpa only [mul_comm] using hM)
  have hpow : (1 + z) ^ M ≤ Real.exp (t : ℝ) := by
    calc
      _ ≤ Real.exp z ^ M := pow_le_pow_left₀ (by positivity)
        (by simpa only [add_comm] using Real.add_one_le_exp z) _
      _ = Real.exp ((M : ℝ) * z) := (Real.exp_nat_mul z M).symm
      _ ≤ _ := Real.exp_le_exp.mpr hMz
  have hr : 0 < x * R := mul_pos hx hR
  calc
    _ ≤ (x / z) ^ (t - 1) * (1 + z) ^ M :=
      binomialTilt M t x z hx.le hz hxz
    _ ≤ (x * R) ^ (t - 1) * Real.exp (t : ℝ) := by
      rw [hratio]
      exact mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by
      have he : Real.exp (t : ℝ) = Real.exp 1 ^ t := by
        simpa only [mul_one] using Real.exp_nat_mul 1 t
      rw [he]
      apply (eq_div_iff hr.ne').2
      have hp : (x * R) ^ (t - 1) * (x * R) = (x * R) ^ t := by
        rw [← pow_succ, show t - 1 + 1 = t by omega]
      calc
        _ = ((x * R) ^ (t - 1) * (x * R)) * Real.exp 1 ^ t := by ring
        _ = _ := by rw [hp, show Real.exp 1 * x * R = Real.exp 1 * (x * R) by ring,
            mul_pow]; ring

/-- The numerical part of Lemma 3 from trace agreement through
degree t-2 and per-degree inverse weight bounds. No local-system
comparison or trace formula is proved by this statement. -/
theorem lemma_three_tail (M t : ℕ) (a b : ℕ → ℝ) (x R : ℝ)
    (hx : 0 < x) (hR : 0 < R) (ht : 1 ≤ t)
    (hsmall : x * R ≤ 1) (hM : (M : ℝ) ≤ R * (t : ℝ))
    (hmatch : ∀ i ∈ Finset.range (M + 1), i < t - 1 → a i = b i)
    (ha : ∀ i ∈ Finset.range (M + 1), |a i| ≤ (M.choose i : ℝ) * x ^ i)
    (hb : ∀ i ∈ Finset.range (M + 1), |b i| ≤ (M.choose i : ℝ) * x ^ i) :
    |(Finset.range (M + 1)).sum a - (Finset.range (M + 1)).sum b| ≤
      2 * ((Real.exp 1 * x * R) ^ t / (x * R)) := by
  have hh := trace_tail_bound (Finset.range (M + 1)) a b
    (fun i => (M.choose i : ℝ) * x ^ i) t hmatch ha hb
  have he : ((Finset.range (M + 1)).filter (fun i => t - 1 ≤ i)).sum
      (fun i => 2 * ((M.choose i : ℝ) * x ^ i)) = 2 * binomialTail M t x := by
    unfold binomialTail
    rw [Finset.mul_sum]
  rw [he] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left
    (binomialTail_exp M t x R hx hR ht hsmall hM) (by norm_num))

#print axioms binomialTilt
#print axioms binomialTail_exp
#print axioms lemma_three_tail

end

end TwinGoldFqt
