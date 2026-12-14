import Mathlib

/-!
# Finite exponential sums: algebraic proof of the pole step (paper p. 3).

Use a shift-and-subtract operator to remove unwanted eigenvalues. This
avoids formalizing holomorphic continuation and the rational generating
function. The coefficients are grouped by distinct complex eigenvalue.
The growth assumption is for every positive power; it need not have a
uniform constant across the arithmetic parameters.
-/

namespace TwinGoldFqt

noncomputable section

def expSum (s : Finset ℂ) (c : ℂ → ℂ) (k : ℕ) : ℂ :=
  s.sum (fun a => c a * a ^ k)

def Growth (f : ℕ → ℂ) (R : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ‖f k‖ ≤ C * R ^ k

theorem growth_from_positive (f : ℕ → ℂ) (R : ℝ) (hR : 0 < R)
    (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ k : ℕ, 0 < k → ‖f k‖ ≤ C * R ^ k) :
    Growth f R := by
  refine ⟨C + ‖f 0‖, by positivity, ?_⟩
  intro k
  cases k with
  | zero =>
      simp only [pow_zero, mul_one]
      linarith
  | succ k =>
      exact (h (k + 1) (by omega)).trans
        (mul_le_mul_of_nonneg_right (by linarith [norm_nonneg (f 0)])
          (pow_nonneg hR.le _))

def shiftSub (b : ℂ) (f : ℕ → ℂ) (k : ℕ) : ℂ :=
  f (k + 1) - b * f k

theorem growth_shift (f : ℕ → ℂ) (R : ℝ) (hR : 0 < R)
    (hg : Growth f R) (b : ℂ) : Growth (shiftSub b f) R := by
  obtain ⟨C, hC, h⟩ := hg
  refine ⟨C * R + ‖b‖ * C, by positivity, ?_⟩
  intro k
  calc
    ‖shiftSub b f k‖ ≤ ‖f (k + 1)‖ + ‖b * f k‖ := norm_sub_le _ _
    _ ≤ C * R ^ (k + 1) + ‖b‖ * (C * R ^ k) := by
      rw [norm_mul]
      exact add_le_add (h _) (mul_le_mul_of_nonneg_left (h _) (norm_nonneg _))
    _ = (C * R + ‖b‖ * C) * R ^ k := by rw [pow_succ]; ring

theorem shift_expSum (s : Finset ℂ) (c : ℂ → ℂ) (b : ℂ) :
    shiftSub b (expSum s c) =
      expSum s (fun a => c a * (a - b)) := by
  funext k
  simp only [shiftSub, expSum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  rw [pow_succ]
  ring

theorem single_mode (a c : ℂ) (R : ℝ) (hR : 0 < R) (hc : c ≠ 0)
    (hg : Growth (fun k => c * a ^ k) R) : ‖a‖ ≤ R := by
  by_contra h
  have hra : R < ‖a‖ := lt_of_not_ge h
  have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  obtain ⟨C, hC, hb⟩ := hg
  have hratio : 1 < ‖a‖ / R := (lt_div_iff₀ hR).2 (by simpa using hra)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (C / ‖c‖) hratio
  rw [div_pow] at hk
  have hlt : C * R ^ k / ‖c‖ < ‖a‖ ^ k := by
    calc
      _ = (C / ‖c‖) * R ^ k := by ring
      _ < _ := (lt_div_iff₀ (pow_pos hR k)).mp hk
  have hc' := (div_lt_iff₀ hcpos).mp hlt
  have hb' := hb k
  simp only [norm_mul, norm_pow] at hb'
  exact (not_lt_of_ge hb') (by simpa [mul_comm] using hc')

/-- Eliminate all modes except a distinguished one. -/
theorem isolate_mode (s : Finset ℂ) (a : ℂ) (R : ℝ) (hR : 0 < R) :
    ∀ (c0 : ℂ) (c : ℂ → ℂ), a ∉ s → c0 ≠ 0 →
      Growth (fun k => c0 * a ^ k + expSum s c k) R → ‖a‖ ≤ R := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro c0 c ha hc hg
      exact single_mode a c0 R hR hc (by simpa [expSum] using hg)
  | @insert b s hb ih =>
      intro c0 c ha hc hg
      have hne : a ≠ b := by
        intro he
        subst b
        exact ha (Finset.mem_insert_self _ _)
      have has : a ∉ s := fun hm => ha (Finset.mem_insert_of_mem hm)
      have hstep :
          shiftSub b (fun k => c0 * a ^ k + expSum (insert b s) c k) =
            (fun k => (c0 * (a - b)) * a ^ k +
              expSum s (fun z => c z * (z - b)) k) := by
        funext k
        have he := congrFun (shift_expSum s c b) k
        change expSum s c (k + 1) - b * expSum s c k =
          expSum s (fun z => c z * (z - b)) k at he
        have hins (j : ℕ) :
            expSum (insert b s) c j = c b * b ^ j + expSum s c j := by
          simp [expSum, hb]
        simp only [shiftSub, hins]
        rw [← he]
        simp only [pow_succ]
        ring
      have hg' := growth_shift _ R hR hg b
      rw [hstep] at hg'
      exact ih (c0 * (a - b)) (fun z => c z * (z - b)) has
        (mul_ne_zero hc (sub_ne_zero.mpr hne)) hg'

theorem spectral_support (s : Finset ℂ) (c : ℂ → ℂ) (R : ℝ)
    (hR : 0 < R) (hg : Growth (expSum s c) R)
    (a : ℂ) (ha : a ∈ s) (hc : c a ≠ 0) : ‖a‖ ≤ R := by
  classical
  apply isolate_mode (s.erase a) a R hR (c a) c (by simp) hc
  have he : (fun k => c a * a ^ k + expSum (s.erase a) c k) =
      expSum s c := by
    funext k
    calc
      _ = expSum (insert a (s.erase a)) c k := by simp only [expSum, Finset.sum_insert (Finset.notMem_erase a s)]
      _ = _ := by rw [Finset.insert_erase ha]
  rw [he]
  exact hg

/-- The first moment bound used after eliminating large eigenvalues. -/
theorem first_moment_bound (s : Finset ℂ) (c : ℂ → ℂ) (R : ℝ)
    (hR : 0 < R) (hg : Growth (expSum s c) R) :
    ‖expSum s c 1‖ ≤ (s.sum (fun a => ‖c a‖)) * R := by
  classical
  calc
    ‖expSum s c 1‖ ≤ s.sum (fun a => ‖c a * a ^ (1 : ℕ)‖) := by
      exact norm_sum_le _ _
    _ ≤ s.sum (fun a => ‖c a‖ * R) := by
      apply Finset.sum_le_sum
      intro a ha
      rw [norm_mul, pow_one]
      by_cases hc : c a = 0
      · simp [hc]
      · exact mul_le_mul_of_nonneg_left (spectral_support s c R hR hg a ha hc)
          (norm_nonneg _)
    _ = _ := by rw [Finset.sum_mul]

#print axioms spectral_support
#print axioms first_moment_bound

end

end TwinGoldFqt
