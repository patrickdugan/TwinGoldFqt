import TwinGoldFqt.AveragedAssembly
import LeanEval.Chowla.ChowlaDraft.PrimeProgressionBound
import LeanEval.Chowla.ChowlaDraft.ReciprocalCancellation
import LeanEval.Chowla.ChowlaDraft.ShortInterval.NormCharacter
import LeanEval.Chowla.ChowlaDraft.ShortInterval.NormPolynomial

/-! Optional cross-project check against LeanEval-solutions 88fe48fb.
Only the primitive character bound and the long comparison are inputs. -/

namespace TwinGoldFqt
open ChowlaAndTwinPrimeOverFqT
variable (K : Type*) [Field K] [Fintype K]

omit [Field K] in
theorem reciprocal_threshold (p : ℕ) (hf : FieldSizeHypothesis K p) :
    128 ≤ (Nat.card K : ℝ) := by
  have hp : 3 ≤ p := by
    have := hf.1.two_le
    obtain ⟨k,hk⟩ := hf.2.1
    omega
  rw [Nat.card_eq_fintype_card]
  change 128 ≤ fieldSize K
  have hq : paperBase p ^ 2 < fieldSize K := hf.2.2
  nlinarith only [hq, paper_base_large p hp, sq_nonneg (paperBase p - 4096)]

theorem external_progression_of_primitive (p : ℕ) [CharP K p]
    (hf : FieldSizeHypothesis K p) {A : ℝ} (hA : 1 ≤ A)
    (hshort : PrimitiveQuadraticShortBound K A) :
    ExternalProgressionSaving K (1/50) := by
  let _ : Fact p.Prime := ⟨hf.1⟩
  obtain ⟨hpos,hlt,hq⟩ := progression_external_threshold K p hf
  have hrec := polynomialCorrectedReciprocalMobiusBound K (reciprocal_threshold K p hf)
  exact exists_primeProgression_power_saving_of_primitive hA hshort hrec hf.2.1 hpos hlt
    (by rw [Nat.card_eq_fintype_card]; exact hq)

theorem twin_and_goldbach_of_primitive_and_support [DecidableEq K] (p : ℕ) [CharP K p]
    (hf : FieldSizeHypothesis K p) {A : ℝ} (hA : 1 ≤ A)
    (hshort : PrimitiveQuadraticShortBound K A)
    (hlong : OddSupportComparison K p hf.1) :
    TheoremOne K ∧ (∃ c : ℝ, 0 < c ∧ PrimePairAsymptotic K c) ∧
      (∃ c : ℝ, 0 < c ∧ GoldbachAsymptotic K c) := by
  exact twin_and_goldbach_of_external_and_support K p hf
    (external_progression_of_primitive K p hf hA hshort) hlong

#print axioms reciprocal_threshold
#print axioms external_progression_of_primitive
#print axioms twin_and_goldbach_of_primitive_and_support
end TwinGoldFqt

/-! Reduce the primitive hypothesis to the numerical conclusion of
ShortInterval/Betti.lean, restricted to nontrivial interior boxes.
The full interval vanishes, and the trivial bound handles small boxes. -/
namespace TwinGoldFqt
noncomputable section
open ChowlaAndTwinPrimeOverFqT Polynomial
open scoped Classical
variable (K : Type*) [Field K] [Fintype K]

def intervalEnvelope (m t : ℕ) : ℝ :=
  2 * (Real.sqrt (Nat.card K) + 1) * ((m-1).choose t : ℝ) * (Nat.card K : ℝ)^((t : ℝ)/2)

def IntervalBettiInput : Prop :=
  ∀ E : Polynomial K, E.Monic → Squarefree E → ∀ a : Polynomial K, ∀ t : ℕ,
  t < E.natDegree → intervalEnvelope K E.natDegree t < (Nat.card K : ℝ)^t →
  ∃ β : ℤ → ℕ,
    (∀ i, β i ≤ if i = t then 2 * (E.natDegree-1).choose t
      else if i = (t : ℤ)+1 then 2 * (E.natDegree-1).choose t else 0) ∧
    ‖((∑ v : Fin t → K, quadraticChar K (MvPolynomial.eval v (intervalNormPoly E a t)) : ℤ) : ℝ)‖ ≤
      ∑ᶠ i : ℤ, (β i : ℝ) * (Fintype.card K : ℝ)^((i : ℝ)/2)

theorem primitive_norm_box (hodd : ringChar K ≠ 2) (E : Polynomial K)
    (hm : E.Monic) (hs : Squarefree E) (χ : MulChar (K[X] ⧸ Ideal.span {E}) ℤ)
    (hc : χ.IsQuadratic) (hp : SquarefreeQuotientPrimitive hm hs χ)
    (a : Polynomial K) (t : ℕ) :
    quadraticShortCharacterSum K E χ a t =
      ∑ v : Fin t → K, quadraticChar K (MvPolynomial.eval v (intervalNormPoly E a t)) := by
  let e := (degreeLTEquiv K t).toEquiv
  let _ : Fintype (degreeLT K t) := Fintype.ofEquiv _ e.symm
  rw [quadraticShortCharacterSum_eq_tsum_quadraticChar_norm hodd hm hs hc hp, tsum_fintype]
  apply Fintype.sum_equiv e
  intro s
  rw [eval_intervalNormPoly hm]
  have he : s.val = ∑ i : Fin t, C (e s i) * X ^ (i : ℕ) := by
    change s.val = ∑ i : Fin t, C (s.val.coeff i) * X ^ (i : ℕ)
    by_cases hz : s.val = 0
    · simp [hz]
    have ht := (natDegree_lt_iff_degree_lt hz).mpr (mem_degreeLT.mp s.property)
    conv_lhs => rw [as_sum_range' s.val t ht]
    rw [Finset.sum_range (fun i => monomial i (s.val.coeff i))]
    simp [C_mul_X_pow_eq_monomial]
  exact congrArg (fun z => quadraticChar K (Algebra.norm K
    (Ideal.Quotient.mk (Ideal.span {E}) (a+z)))) he

theorem interval_betti_cost (m t : ℕ) (β : ℤ → ℕ)
    (hb : ∀ i, β i ≤ if i = t then 2 * (m-1).choose t
      else if i = (t : ℤ)+1 then 2 * (m-1).choose t else 0) :
    ∑ᶠ i : ℤ, (β i : ℝ) * (Fintype.card K : ℝ)^((i : ℝ)/2) ≤ intervalEnvelope K m t := by
  let q := (Fintype.card K : ℝ)
  have hq : 0 < q := by unfold q; positivity
  let g := fun i : ℤ => (β i : ℝ) * q^((i : ℝ)/2)
  have hs : Function.support g ⊆ (↑({(t : ℤ), (t : ℤ)+1} : Finset ℤ) : Set ℤ) := by
    intro i hi
    by_contra h
    simp only [Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton,not_or] at h
    have hz := hb i
    simp only [ite_eq_right h.1,ite_eq_right h.2,Nat.le_zero] at hz
    exact hi (by simp [g,hz])
  change ∑ᶠ i, g i ≤ _
  rw [finsum_eq_sum_of_support_subset _ hs, Finset.sum_pair (by omega)]
  have ha := hb t
  have hc := hb ((t : ℤ)+1)
  rw [ite_eq_left rfl] at ha
  rw [ite_eq_right (by omega), ite_eq_left rfl] at hc
  have he : q^(((t : ℝ)+1)/2) = Real.sqrt q * q^((t : ℝ)/2) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_add hq]; congr 1; ring
  unfold g intervalEnvelope
  rw [Nat.card_eq_fintype_card]
  push_cast
  rw [he]
  calc
    _ ≤ ((2*(m-1).choose t : ℕ) : ℝ) * q^((t : ℝ)/2) +
        ((2*(m-1).choose t : ℕ) : ℝ) * (Real.sqrt q * q^((t : ℝ)/2)) := by gcongr
    _ = _ := by unfold q; push_cast; ring

theorem primitive_of_interval_betti (hodd : ringChar K ≠ 2) (H : IntervalBettiInput K) :
    PrimitiveQuadraticShortBound K (2*(Real.sqrt (Nat.card K)+1)) := by
  intro E hm hs χ hc hn hp a t ht
  change ‖quadraticShortCharacterSum K E χ a t‖ ≤ intervalEnvelope K E.natDegree t
  rcases ht.eq_or_lt with he | he
  · rw [he,quadraticShortCharacterSum_natDegree_eq_zero E hm χ hn, norm_zero]
    unfold intervalEnvelope
    positivity
  rcases lt_or_ge (intervalEnvelope K E.natDegree t) ((Nat.card K : ℝ)^t) with hl | hl
  · obtain ⟨β,hb,hbound⟩ := H E hm hs a t he hl
    rw [primitive_norm_box K hodd E hm hs χ hc hp a t,← Int.norm_cast_real]
    exact hbound.trans (interval_betti_cost K _ t β hb)
  apply le_trans _ hl
  rw [primitive_norm_box K hodd E hm hs χ hc hp a t, Nat.card_eq_fintype_card]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _v : Fin t → K, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro v _
      rw [← Int.norm_cast_real,Real.norm_eq_abs,← Int.cast_abs]
      exact_mod_cast quadratic_abs_le_one K _
    _ = _ := by simp

theorem progression_of_interval_betti (p : ℕ) [CharP K p]
    (hf : FieldSizeHypothesis K p) (H : IntervalBettiInput K) :
    ExternalProgressionSaving K (1/50) := by
  have hodd : ringChar K ≠ 2 := by
    rw [CharP.ringChar_of_prime_eq_zero hf.1 (CharP.cast_eq_zero K p)]
    obtain ⟨k,hk⟩ := hf.2.1
    omega
  exact external_progression_of_primitive K p hf (by linarith [Real.sqrt_nonneg (Nat.card K)])
    (primitive_of_interval_betti K hodd H)

#print axioms primitive_norm_box
#print axioms interval_betti_cost
#print axioms primitive_of_interval_betti
#print axioms progression_of_interval_betti
end
end TwinGoldFqt

namespace TwinGoldFqt
theorem twin_and_goldbach_of_betti_and_averaged (K : Type*) [Field K] [Fintype K]
    (p : ℕ) [CharP K p] (hf : FieldSizeHypothesis K p)
    (H : IntervalBettiInput K) (Hlong : AveragedRegularInput K p) :
    TheoremOne K ∧ (∃ c : ℝ, 0 < c ∧ PrimePairAsymptotic K c) ∧
      (∃ c : ℝ, 0 < c ∧ GoldbachAsymptotic K c) :=
  twin_and_goldbach_of_averaged K p hf (progression_of_interval_betti K p hf H) Hlong

#print axioms twin_and_goldbach_of_betti_and_averaged
end TwinGoldFqt
