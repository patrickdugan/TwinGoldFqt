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

/-- A single degree threshold works for all shifts and all targets.  Here the
Goldbach target is given by its coefficients, with no parametrization assumed. -/
def UniformPrimeWitnesses : Prop :=
  ∃ N : ℕ, ∀ n ≥ N,
    (∀ h : Polynomial K, h ≠ 0 → h.natDegree < n →
      ∃ f : Polynomial K, f.Monic ∧ f.natDegree = n ∧ Irreducible f ∧
        (f+h).Monic ∧ (f+h).natDegree = n ∧ Irreducible (f+h)) ∧
    (∀ T : Polynomial K, T.natDegree = n → T.leadingCoeff = 2 →
      ∃ f g : Polynomial K, f.Monic ∧ f.natDegree = n ∧ Irreducible f ∧
        g.Monic ∧ g.natDegree = n ∧ Irreducible g ∧ f+g = T)

theorem witnesses_of_asymptotics (hq : 3 ≤ fieldSize K) (h2 : (2 : K) ≠ 0)
    (ht : ∃ c : ℝ, 0 < c ∧ PrimePairAsymptotic K c)
    (hg : ∃ c : ℝ, 0 < c ∧ GoldbachAsymptotic K c) : UniformPrimeWitnesses K := by
  classical
  obtain ⟨c,hc,H⟩ := ht
  obtain ⟨d,hd,G⟩ := hg
  obtain ⟨N,hN⟩ := twin_count_eventually_positive K hq c hc H
  obtain ⟨M,hM⟩ := goldbach_count_eventually_positive K hq h2 d hd G
  refine ⟨max N M,fun n hn => ⟨?_,?_⟩⟩
  · intro h hne hdeg
    have hp := hN n (le_max_left N M |>.trans hn) h ⟨hne,hdeg⟩
    unfold pairCount at hp
    rw [Nat.cast_pos, Finset.card_pos] at hp
    obtain ⟨f,hf⟩ := hp
    obtain ⟨hf,hi,hj⟩ := Finset.mem_filter.mp hf
    obtain ⟨hf1,hf2⟩ := (mem_monics_iff K n f).mp hf
    obtain ⟨hg1,hg2⟩ := (mem_monics_iff K n _).mp (monic_shift K n f h hf hdeg)
    exact ⟨f,hf1,hf2,hi,hg1,hg2,hj⟩
  · intro T hdeg hlc
    let h := T - (Polynomial.X^n + Polynomial.X^n)
    have hh : h ∈ residues K n := by
      apply (mem_residues_iff K n h).mpr
      intro k hk
      rcases hk.eq_or_lt with rfl | hlt
      · have htop : T.coeff n = 2 := by
          rw [← hdeg, Polynomial.coeff_natDegree, hlc]
        simp [h,htop,one_add_one_eq_two]
      · have hzero := Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hlt)
        simp [h,hzero,Polynomial.coeff_X_pow,hlt.ne']
    have hp := hM n (le_max_right N M |>.trans hn) h hh
    unfold goldbachCount mappedPairCount at hp
    rw [Nat.cast_pos, Finset.card_pos] at hp
    obtain ⟨f,hf⟩ := hp
    obtain ⟨hf,hi⟩ := Finset.mem_filter.mp hf
    obtain ⟨g,hg,hi,hj,he⟩ := (goldbach_pair_iff K n h f hh hf).mp hi
    obtain ⟨hf1,hf2⟩ := (mem_monics_iff K n f).mp hf
    obtain ⟨hg1,hg2⟩ := (mem_monics_iff K n g).mp hg
    exact ⟨f,g,hf1,hf2,hi,hg1,hg2,hj,he.trans (by simp [goldbachTarget,h])⟩

#print axioms witnesses_of_asymptotics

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
