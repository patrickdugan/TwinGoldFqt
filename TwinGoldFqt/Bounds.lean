import Mathlib
import TwinGoldFqt.Pole

/-! Numerical and finite-sum implications of the cohomological inputs.
The geometric hypotheses are parameters of the theorems below. -/

namespace TwinGoldFqt

noncomputable section

/-- Lemma 1: the numerical deletion/restriction induction. The input
recurrence and degree-zero bound require a geometric proof. -/
theorem hyperplane_betti_bound (b : ℕ → ℕ → ℕ)
    (hbase : ∀ i, b 0 i ≤ Nat.choose 0 i)
    (hzero : ∀ s, b s 0 ≤ 1)
    (hrec : ∀ s i, b (s + 1) (i + 1) ≤ b s i + b s (i + 1)) :
    ∀ s i, b s i ≤ Nat.choose s i := by
  intro s
  induction s with
  | zero => exact hbase
  | succ s ih =>
      intro i
      cases i with
      | zero => simpa using hzero (s + 1)
      | succ i =>
          rw [Nat.choose_succ_succ]
          exact (hrec s i).trans (Nat.add_le_add (ih i) (ih (i + 1)))

/-- Lemma 2: sum the bounds for the successive sections, after using
binomial symmetry to write choose (k+r) r. -/
theorem quadric_total_bound (r d : ℕ) (b : ℕ → ℕ)
    (h : ∀ k, k ≤ d → b k ≤ 2 ^ r * Nat.choose (k + r) r) :
    (Finset.range (d + 1)).sum b ≤
      2 ^ r * Nat.choose (d + r + 1) (r + 1) := by
  calc
    _ ≤ (Finset.range (d + 1)).sum (fun k => 2 ^ r * Nat.choose (k + r) r) := by
      apply Finset.sum_le_sum
      intro k hk
      apply h
      have := Finset.mem_range.mp hk
      omega
    _ = _ := by rw [← Finset.mul_sum, Nat.sum_range_add_choose]

/-- Lemma 3: cancel low cohomological degrees and use per-degree
trace bounds on the rest. B can be the weight times a Betti bound. -/
theorem trace_tail_bound (s : Finset ℕ) (a b B : ℕ → ℝ) (t : ℕ)
    (hmatch : ∀ i ∈ s, i < t - 1 → a i = b i)
    (ha : ∀ i ∈ s, |a i| ≤ B i)
    (hb : ∀ i ∈ s, |b i| ≤ B i) :
    |s.sum a - s.sum b| ≤
      (s.filter (fun i => t - 1 ≤ i)).sum (fun i => 2 * B i) := by
  classical
  rw [← Finset.sum_sub_distrib, Finset.sum_filter]
  calc
    |s.sum (fun i => a i - b i)| ≤ s.sum (fun i => |a i - b i|) := by
      simpa only [Real.norm_eq_abs] using (norm_sum_le s (fun i => a i - b i))
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i hi
      by_cases h : t - 1 ≤ i
      · rw [if_pos h]
        calc
          |a i - b i| ≤ |a i| + |b i| := by
            simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (a i) (-b i)
          _ ≤ B i + B i := add_le_add (ha i hi) (hb i hi)
          _ = 2 * B i := by ring
      · rw [if_neg h, hmatch i hi (lt_of_not_ge h), sub_self, abs_zero]

/-- The paper's exact divisor cutoff. -/
def cutoff (n : ℕ) : ℕ := 101 * n / 200

theorem short_dimension_slack (n m : ℕ) (h : m ≤ cutoff n) :
    100 * (n - m) ≥ 49 * n := by
  unfold cutoff at h
  omega

theorem long_dimension_slack (n j k : ℕ)
    (hj : cutoff n < j) (hk : 2 * k ≤ n) :
    n < 200 * (j - k) := by
  unfold cutoff at hj
  omega

/-- The exponent saving in the non-error part of the derivative-fiber
average (before absorbing the sublinear term). -/
theorem fiber_exponent_slack (n d t : ℝ)
    (hd : n / 200 < d) (ht : t ≤ d / 3 + 1) :
    d / 2 + t < d - n / 1200 + 1 := by linarith

/-- Algebraic vanishing of a differential commuting with two distinct
scalar actions. Models the row-separation step on p. 3. -/
theorem commuting_scalars_zero (x y v : ℚ) (hne : x ≠ y)
    (h : x * v = y * v) : v = 0 := by
  have hz : (x - y) * v = 0 := by
    calc
      _ = x * v - y * v := by ring
      _ = 0 := sub_eq_zero.mpr h
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne)

#print axioms hyperplane_betti_bound
#print axioms quadric_total_bound
#print axioms trace_tail_bound
#print axioms short_dimension_slack
#print axioms long_dimension_slack
#print axioms fiber_exponent_slack
#print axioms commuting_scalars_zero

end

end TwinGoldFqt
