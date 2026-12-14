import TwinGoldFqt.MeanTail

/-! Numerical interface to the progression theorem in LeanEval-solutions
88fe48fb. These are comparisons of hypotheses only. -/
namespace TwinGoldFqt
noncomputable section
variable (K : Type*) [Field K] [Fintype K]

theorem progression_external_range (n m : ℕ) (hm : m ≤ cutoff n) :
    (1 - 1/50 : ℝ) * (m : ℝ) ≤ ((n-m : ℕ) : ℝ) := by
  unfold cutoff at hm
  have h : 49*m ≤ 50*(n-m) := by omega
  have h' : 49*(m : ℝ) ≤ 50*((n-m : ℕ) : ℝ) := by exact_mod_cast h
  linarith

theorem progression_external_threshold (p : ℕ) (hf : FieldSizeHypothesis K p) :
    (0 : ℝ) < 1/50 ∧ (1/50 : ℝ) < 1/32 ∧
    (p : ℝ)^2*(Real.exp 1)^2*(1+50/(1-32*(1/50)))^2 < fieldSize K := by
  refine ⟨by norm_num,by norm_num,lt_of_le_of_lt ?_ hf.2.2⟩
  rw [mul_pow,mul_pow]
  have h : (1+50/(1-32*(1/50)) : ℝ)^2 ≤ 600^2 := by norm_num
  calc
    _ ≤ (p : ℝ)^2*(Real.exp 1)^2*600^2 := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

/-- Reduce arbitrary residue representatives to the external degree range,
even when the original representative has degree greater than n. -/
theorem progression_external_representative (n : ℕ) (g a : Polynomial K)
    (hg : g.Monic) (hm : g.natDegree ≤ cutoff n) (hc : IsCoprime a g) :
    ∃ b : Polynomial K, b.degree < (↑n : WithBot ℕ) ∧ IsCoprime b g ∧
      progression K n g a = progression K n g b := by
  classical
  let b := a %ₘ g
  have hd : g ∣ a-b := remainder_congr K g a hg
  have hmn : g.natDegree ≤ n := by unfold cutoff at hm; omega
  refine ⟨b,?_,(coprime_congr K a b g hd).mp hc,?_⟩
  · have h := Polynomial.degree_modByMonic_lt a hg
    rw [Polynomial.degree_eq_natDegree hg.ne_zero] at h
    exact lt_of_lt_of_le h (by exact_mod_cast hmn)
  · have he : (monics K n).filter (fun f => g ∣ f-a) =
        (monics K n).filter (fun f => g ∣ f-b) := by
      ext f
      simp only [Finset.mem_filter]
      refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
      · convert dvd_add h hd using 1
        ring
      · convert dvd_sub h hd using 1
        ring
    unfold progression
    rw [he]

/-- Local transcription of the *conclusion* of the external estimate
at ω = 1/50. The external arithmetic and its proof are not imported. -/
def EventualProgressionEstimate (δ C : ℝ) (d₀ : ℕ) : Prop :=
  ∀ d ≥ d₀, ∀ M a : Polynomial K, M.Monic → Squarefree M → IsCoprime a M →
    a.degree < (↑(M.natDegree+d) : WithBot ℕ) →
    (1 - 1/50 : ℝ) * (M.natDegree : ℝ) ≤ (d : ℝ) →
    |(∑ g ∈ monics K d, vonMangoldt K (a+g*M)) -
      fieldSize K ^ (M.natDegree+d) / totient K M| ≤
        C * Real.rpow (fieldSize K) ((1-δ)*(d : ℝ))

/-- No loss of uniformity when removing d₀. Below the threshold,
n ≤ 3d₀ and both nonnegative quantities are at most q^n. -/
theorem short_of_eventual_progression (δ C : ℝ) (d₀ : ℕ)
    (hδ : 0 < δ) (hC : 0 ≤ C) (H : EventualProgressionEstimate K δ C d₀) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/4 ∧ ShortProgression K ε := by
  classical
  let ε := min δ (1/4)
  have hε : ε ≤ 1/4 := min_le_right _ _
  have hq := fieldSize_gt_one K
  have hq0 : 0 < fieldSize K := by linarith
  refine ⟨ε,lt_min hδ (by norm_num),hε,C+fieldSize K^(3*d₀),by positivity,?_⟩
  intro n g a hg hs hm hj hc
  let d := n-g.natDegree
  have hmn : g.natDegree ≤ n := by unfold cutoff at hj; omega
  have hn : 0 < n := by omega
  have hd : g.natDegree + d = n := Nat.add_sub_of_le hmn
  have hrate : 1 ≤ Real.rpow (fieldSize K) ((1-ε)*(d : ℝ)) :=
    Real.one_le_rpow hq.le (mul_nonneg (by linarith) (by positivity))
  by_cases ht : d₀ ≤ d
  · obtain ⟨b,hb,hcop,he⟩ := progression_external_representative K n g a hg hj hc
    have hb' : b.natDegree < n := by
      by_cases hz : b = 0
      · simpa [hz] using hn
      · rw [Polynomial.degree_eq_natDegree hz] at hb
        exact_mod_cast hb
    have he' : (∑ f ∈ monics K d, vonMangoldt K (b+f*g)) = progression K n g b := by
      simpa only [mul_comm g,d] using progression_reindex K n g.natDegree g b
        ((mem_monics_iff K _ _).mpr ⟨hg,rfl⟩) hmn hb'
    have hmain := H d ht g b hg hs hcop (by rw [hd]; exact hb)
      (progression_external_range n _ hj)
    rw [he',hd] at hmain
    rw [he]
    apply hmain.trans
    apply mul_le_mul (le_add_of_nonneg_right (by positivity)) _
      (Real.rpow_nonneg hq0.le _) (by positivity)
    exact Real.rpow_le_rpow_of_exponent_le hq.le
      (mul_le_mul_of_nonneg_right (sub_le_sub_left (min_le_left δ (1/4)) 1) (Nat.cast_nonneg d))
  · have hsmall : n ≤ 3*d₀ := by unfold cutoff at hj; dsimp [d] at ht; omega
    have hsum : progression K n g a ≤ fieldSize K ^ n := by
      rw [← total_vonMangoldt K n hn]
      unfold progression
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun f _ _ => vonMangoldt_nonneg K f)
    have hpos : 0 ≤ progression K n g a := by
      unfold progression
      exact Finset.sum_nonneg (fun f _ => vonMangoldt_nonneg K f)
    have hφ := totient_ge_one K g hm
    have hdiv := div_le_self (pow_nonneg hq0.le n) hφ
    have hnon := div_nonneg (pow_nonneg hq0.le n) (zero_le_one.trans hφ)
    calc
      _ ≤ fieldSize K ^ n := abs_le.mpr ⟨by linarith,by linarith⟩
      _ ≤ fieldSize K ^ (3*d₀) := pow_le_pow_right₀ hq.le hsmall
      _ ≤ C+fieldSize K ^ (3*d₀) := le_add_of_nonneg_left hC
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hrate

#print axioms short_of_eventual_progression
#print axioms progression_external_range
#print axioms progression_external_threshold
#print axioms progression_external_representative

/-! Arithmetic transport for LeanEval-solutions 88fe48fb. These definitions
spell out the external conventions using local definitions. See the source ledger for
the declaration paths. No external estimate is imported by this section. -/

open UniqueFactorizationMonoid
attribute [local instance] Classical.propDecidable

abbrev ExternalMonicDegree (d : ℕ) :=
  {f : Polynomial K // f.Monic ∧ f.natDegree = d}

def externalMangoldt (f : Polynomial K) : ℕ := by
  classical
  exact if (normalizedFactors f).toFinset.card = 1 then
    ∑ P ∈ (normalizedFactors f).toFinset, P.natDegree
  else 0

def externalTotient (M : Polynomial K) : ℕ :=
  Nat.card (Polynomial K ⧸ Ideal.span {M})ˣ

def externalProgressionSum (M a : Polynomial K) (d : ℕ) : ℝ :=
  ∑' g : ExternalMonicDegree K d, (externalMangoldt K (a + g.val * M) : ℝ)

theorem external_mangoldt_eq (f : Polynomial K) (hf : f.Monic) :
    (externalMangoldt K f : ℝ) = vonMangoldt K f := by
  classical
  rw [vonMangoldt_support K f hf, ← factorSupport_eq_primeDivisors K f hf.ne_zero]
  unfold externalMangoldt factorSupport
  split_ifs <;> simp

theorem residue_unit_iff (M a : Polynomial K) :
    IsUnit (AdjoinRoot.mk M a) ↔ IsCoprime a M := by
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨b,hb⟩ := AdjoinRoot.mk_surjective (↑(u⁻¹) : AdjoinRoot M)
    have he : AdjoinRoot.mk M (a*b-1) = 0 := by
      rw [map_sub,map_mul,map_one,← hu,hb]
      simp
    obtain ⟨c,hc⟩ := AdjoinRoot.mk_eq_zero.mp he
    refine ⟨b,-c,?_⟩
    linear_combination hc
  · intro h
    have hm := h.map (AdjoinRoot.mk M)
    have hz : AdjoinRoot.mk M M = 0 := AdjoinRoot.mk_eq_zero.mpr dvd_rfl
    rwa [hz,isCoprime_zero_right] at hm

/-- Reduced representatives give every unit exactly once, also for M = 1. -/
theorem external_totient_eq (M : Polynomial K) (hm : M.Monic) :
    (externalTotient K M : ℝ) = totient K M := by
  classical
  let encode : ↥(unitResidues K M) → (AdjoinRoot M)ˣ := fun a =>
    ((residue_unit_iff K M a.val).mpr (Finset.mem_filter.mp a.property).2).unit
  have hinj : Function.Injective encode := by
    intro a b h
    have he : AdjoinRoot.mk M a.val = AdjoinRoot.mk M b.val :=
      congrArg (fun u : (AdjoinRoot M)ˣ => u.val) h
    apply Subtype.ext
    exact (residue_remainder_unique K M a.val a.val hm
      (Finset.mem_filter.mp a.property).1 (by simp)).symm.trans
        (residue_remainder_unique K M a.val b.val hm
          (Finset.mem_filter.mp b.property).1 (AdjoinRoot.mk_eq_mk.mp he))
  have hsurj : Function.Surjective encode := by
    intro u
    obtain ⟨f,hf⟩ := AdjoinRoot.mk_surjective u.val
    have he : AdjoinRoot.mk M (f %ₘ M) = u.val :=
      (AdjoinRoot.mk_eq_mk.mpr (remainder_congr K M f hm)).symm.trans hf
    have hu : IsCoprime (f %ₘ M) M := (residue_unit_iff K M _).mp (he.symm ▸ u.isUnit)
    exact ⟨⟨_,Finset.mem_filter.mpr ⟨residue_remainder_mem K M f hm,hu⟩⟩,Units.ext he⟩
  have hc := Nat.card_congr (Equiv.ofBijective encode ⟨hinj,hsurj⟩)
  rw [Nat.card_eq_fintype_card,Fintype.card_coe] at hc
  change (Nat.card (AdjoinRoot M)ˣ : ℝ) = ((unitResidues K M).card : ℝ)
  rw [hc]

theorem external_progression_sum_eq (d : ℕ) (M a : Polynomial K)
    (hm : M.Monic) (ha : a.degree < (↑(M.natDegree+d) : WithBot ℕ)) :
    externalProgressionSum K M a d = ∑ g ∈ monics K d, vonMangoldt K (a+g*M) := by
  classical
  let e : ↥(monics K d) ≃ ExternalMonicDegree K d :=
    ⟨fun g => ⟨g.val,(mem_monics_iff K d _).mp g.property⟩,
     fun g => ⟨g.val,(mem_monics_iff K d _).mpr g.property⟩,
     fun _ => rfl,fun _ => rfl⟩
  unfold externalProgressionSum
  rw [← Equiv.tsum_eq e,tsum_fintype,← Finset.sum_attach (monics K d)
    (fun g => vonMangoldt K (a+g*M))]
  apply Finset.sum_congr rfl
  intro g _
  change (externalMangoldt K (a+g.val*M) : ℝ) = _
  apply external_mangoldt_eq
  obtain ⟨hg,hd⟩ := (mem_monics_iff K d _).mp g.property
  rw [add_comm]
  apply (hg.mul hm).add_of_left
  rw [Polynomial.degree_eq_natDegree (hg.mul hm).ne_zero,hg.natDegree_mul hm,hd,Nat.add_comm]
  exact ha

/-- The conclusion of exists_primeProgression_power_saving_of_primitive
with its original order of quantifiers, norm, cardinality and summation. -/
def ExternalProgressionSaving (ω : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∃ d₀ : ℕ,
    ∀ d : ℕ, d₀ ≤ d → ∀ M a : Polynomial K, M.Monic → Squarefree M → IsCoprime a M →
    a.degree < (↑(M.natDegree+d) : WithBot ℕ) → (1-ω)*(M.natDegree : ℝ) ≤ d →
    ‖externalProgressionSum K M a d -
      (Nat.card K : ℝ)^(M.natDegree+d)/(externalTotient K M : ℝ)‖ ≤
        C*(Nat.card K : ℝ)^((1-δ)*(d : ℝ))

theorem eventual_progression_of_external (H : ExternalProgressionSaving K (1/50)) :
    ∃ δ C : ℝ, ∃ d₀ : ℕ, 0 < δ ∧ 0 ≤ C ∧ EventualProgressionEstimate K δ C d₀ := by
  obtain ⟨δ,hδ,C,hC,d₀,h⟩ := H
  refine ⟨δ,C,d₀,hδ,hC.le,?_⟩
  intro d hd M a hm hs hc ha hw
  have he := h d hd M a hm hs hc ha hw
  rw [external_progression_sum_eq K d M a hm ha,external_totient_eq K M hm,
    Nat.card_eq_fintype_card,Real.norm_eq_abs] at he
  exact he

#print axioms external_mangoldt_eq
#print axioms residue_unit_iff
#print axioms external_totient_eq
#print axioms external_progression_sum_eq
#print axioms eventual_progression_of_external
end
end TwinGoldFqt
