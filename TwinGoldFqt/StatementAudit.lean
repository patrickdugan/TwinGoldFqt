import TwinGoldFqt.UniformPositivity
import TwinGoldFqt.ComparisonRoute

/-! Regression checks for the quantifiers and conventions in the manuscript.
These are definitional equalities. They do not supply any analytic estimates. -/
namespace TwinGoldFqt
noncomputable section
attribute [local instance] Classical.propDecidable
variable (K : Type*) [Field K] [Fintype K]

theorem weighted_statement_iff :
    TheoremOne K ↔
    ∃ c : ℝ, 0 < c ∧ ∃ A : ℝ, 0 ≤ A ∧ ∀ (n : ℕ) (h : Polynomial K),
      h ≠ 0 ∧ h.natDegree < n →
      |(∑ f ∈ monics K n, vonMangoldt K f * vonMangoldt K (f+h)) -
        singularSeries K h * (Fintype.card K : ℝ)^n| ≤
        A * Real.rpow (Fintype.card K) ((1-c)*(n : ℝ)) := Iff.rfl

theorem twin_count_statement_iff (c : ℝ) :
    PrimePairAsymptotic K c ↔
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (n : ℕ) (h : Polynomial K),
      h ≠ 0 ∧ h.natDegree < n →
      |(((monics K n).filter (fun f => Irreducible f ∧ Irreducible (f+h))).card : ℝ) -
        singularSeries K h * (Fintype.card K : ℝ)^n / (n : ℝ)^2| ≤
        A * Real.rpow (Fintype.card K) ((1-c)*(n : ℝ)) / (n : ℝ)^2 := Iff.rfl

theorem goldbach_statement_iff (c : ℝ) :
    GoldbachAsymptotic K c ↔
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (n : ℕ) (h : Polynomial K),
      0 < n → h ∈ residues K n →
      let T := (Polynomial.X : Polynomial K)^n + Polynomial.X^n + h
      |(((monics K n).filter (fun f => Irreducible f ∧ Irreducible (T-f))).card : ℝ) -
        singularSeries K T * (Fintype.card K : ℝ)^n / (n : ℝ)^2| ≤
        A * Real.rpow (Fintype.card K) ((1-c)*(n : ℝ)) / (n : ℝ)^2 := Iff.rfl

#print axioms weighted_statement_iff
#print axioms twin_count_statement_iff
#print axioms goldbach_statement_iff

/- Additional coverage for supporting lemmas omitted by the original
per-file reports. Keep the verified source modules unchanged. -/
#print axioms assemble
#print axioms monic_shift_back
#print axioms lowPoly_coeff_ge
#print axioms lowPoly_injective
#print axioms monics_add_residue
#print axioms monics_sub_residue
#print axioms residues_add
#print axioms residues_sub
#print axioms oddFactors_subset
#print axioms qpow_add
#print axioms qpow_mono
#print axioms qpow_nat
#print axioms qpow_nonneg
#print axioms growth_from_positive
#print axioms growth_shift
#print axioms isolate_mode
#print axioms shift_expSum
#print axioms single_mode
#print axioms choose_le_two_pow
end
end TwinGoldFqt
