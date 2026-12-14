import TwinGoldFqt.Progression
import TwinGoldFqt.Absorption

/-!
Conditional Proposition 1, pp. 2–3 of Lichtman (Hexagon 2612.01398v1).
The root and unit traces must describe a common sequence in every
positive extension degree. Explicit interfaces supply this
geometric comparison, the base-field identification, and the mean.
The analytic argument, including the precise delta, is proved here.
-/

namespace TwinGoldFqt

noncomputable section

def paperBase (p : ℕ) : ℝ := 600 * Real.exp 1 * (p : ℝ)

def paperDelta (q B : ℝ) : ℝ :=
  Real.log (Real.sqrt q / B) / (2 * Real.log q)

theorem paper_base_large (p : ℕ) (hp : 3 ≤ p) : 4096 ≤ paperBase p := by
  have he : (5 : ℝ) / 2 ≤ Real.exp 1 := by
    have h := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) (by norm_num) 3
    norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢
    linarith
  have hp' : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  unfold paperBase
  nlinarith [mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hp')]

theorem paper_delta_properties (q B : ℝ) (hB : 4096 ≤ B) (hq : B ^ 2 < q) :
    1 < q ∧ 0 < paperDelta q B ∧ 2 * paperDelta q B < 1 / 2 ∧
      2 * paperDelta q B * Real.log q = Real.log q / 2 - Real.log B := by
  have hB0 : 0 < B := by linarith
  have hq1 : 1 < q := by nlinarith
  have hq0 : 0 < q := by linarith
  have hlq := Real.log_pos hq1
  have hlB : 0 < Real.log B := Real.log_pos (by linarith)
  have hsq : B < Real.sqrt q := by
    have hh := Real.sq_sqrt hq0.le
    have hs := Real.sqrt_nonneg q
    nlinarith
  have hratio : 1 < Real.sqrt q / B := (lt_div_iff₀ hB0).2 (by simpa using hsq)
  have hdpos : 0 < paperDelta q B := by
    unfold paperDelta
    exact div_pos (Real.log_pos hratio) (by positivity)
  have hident : 2 * paperDelta q B * Real.log q =
      Real.log q / 2 - Real.log B := by
    unfold paperDelta
    rw [Real.log_div (ne_of_gt (lt_trans hB0 hsq)) hB0.ne', Real.log_sqrt hq0.le]
    field_simp [hlq.ne'] <;> ring
  refine ⟨hq1, hdpos, ?_, hident⟩
  apply lt_of_mul_lt_mul_right _ hlq.le
  rw [hident]
  linarith

/-- A slightly looser integer bound than the paper's fractional power
of two: D >= 0.49 n implies D+5n <= 12D, and 2^12 <= 600 e p. -/
theorem multiplicity_envelope (B : ℝ) (hB : 4096 ≤ B) (D n : ℕ)
    (hD : 49 * n ≤ 100 * D) :
    (2 : ℝ) ^ (D + 5 * n + 2) ≤ 4 * B ^ D := by
  have hdeg : D + 5 * n ≤ 12 * D := by omega
  calc
    _ = 4 * (2 : ℝ) ^ (D + 5 * n) := by rw [pow_add]; norm_num; ring
    _ ≤ 4 * (2 : ℝ) ^ (12 * D) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hdeg) (by norm_num)
    _ = 4 * (4096 : ℝ) ^ D := by rw [pow_mul]; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) hB _) (by norm_num)

theorem rate_identity (q B : ℝ) (hB : 4096 ≤ B) (hq : B ^ 2 < q) (D : ℕ) :
    B ^ D * Real.rpow q ((D : ℝ) / 2) =
      Real.rpow q ((1 - 2 * paperDelta q B) * (D : ℝ)) := by
  obtain ⟨hq1, _, _, hd⟩ := paper_delta_properties q B hB hq
  have hB0 : 0 < B := by linarith
  have hq0 : 0 < q := by linarith
  rw [← Real.rpow_natCast B D]
  change B ^ (D : ℝ) * q ^ ((D : ℝ) / 2) =
    q ^ ((1 - 2 * paperDelta q B) * (D : ℝ))
  rw [Real.rpow_def_of_pos hB0, Real.rpow_def_of_pos hq0,
    Real.rpow_def_of_pos hq0, ← Real.exp_add]
  congr 1
  have hh := congrArg (fun x : ℝ => x * (D : ℝ)) hd
  linarith only [hh]

/-- The uniform constant is chosen before n and D. This includes the
missing-prime-power mean correction, at most n. -/
theorem progression_rate (q B : ℝ) (hB : 4096 ≤ B) (hq : B ^ 2 < q) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ D n : ℕ, 49 * n ≤ 100 * D →
      (n : ℝ) * 2 ^ (D + 5 * n + 2) * Real.rpow q (((D : ℝ) + 1) / 2) + n ≤
        A * Real.rpow q ((1 - paperDelta q B) * (D : ℝ)) := by
  obtain ⟨hq1, hd, hdu, _⟩ := paper_delta_properties q B hB hq
  have hq0 : 0 < q := by linarith
  let Q := Real.rpow q (1 / 2)
  have hQ : 0 < Q := Real.rpow_pos_of_pos hq0 _
  obtain ⟨A, hA, ha⟩ := polynomial_absorption q (paperDelta q B)
    (2 * paperDelta q B) hq1 (by linarith) 1
  refine ⟨3 * (4 * Q + 1) * A, by positivity, ?_⟩
  intro D n hD
  have hnD : (n : ℝ) ≤ 3 * (D : ℝ) := by
    have h : n ≤ 3 * D := by omega
    exact_mod_cast h
  have hs : Real.rpow q (((D : ℝ) + 1) / 2) =
      Real.rpow q ((D : ℝ) / 2) * Q := by
    calc
      _ = Real.rpow q ((D : ℝ) / 2 + 1 / 2) := by congr 1 <;> ring
      _ = _ := Real.rpow_add hq0 _ _
  let R := Real.rpow q ((1 - 2 * paperDelta q B) * (D : ℝ))
  have hR : 1 ≤ R := Real.one_le_rpow hq1.le (mul_nonneg (by linarith) (by positivity))
  have hR0 : 0 ≤ R := by linarith
  have hpair : (n : ℝ) * 2 ^ (D + 5 * n + 2) *
      Real.rpow q (((D : ℝ) + 1) / 2) ≤ 4 * Q * (n : ℝ) * R := by
    calc
      _ ≤ (n : ℝ) * (4 * B ^ D) * Real.rpow q (((D : ℝ) + 1) / 2) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (multiplicity_envelope B hB D n hD) (by positivity))
          (Real.rpow_nonneg hq0.le _)
      _ = 4 * Q * (n : ℝ) * R := by
        rw [hs]
        dsimp only [R]
        rw [← rate_identity q B hB hq D]
        ring
  have hmean : (n : ℝ) ≤ (n : ℝ) * R := by
    simpa using mul_le_mul_of_nonneg_left hR (by positivity : 0 ≤ (n : ℝ))
  calc
    _ ≤ 4 * Q * (n : ℝ) * R + (n : ℝ) * R := add_le_add hpair hmean
    _ = (4 * Q + 1) * (n : ℝ) * R := by ring
    _ ≤ (4 * Q + 1) * (3 * (D : ℝ)) * R :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnD (by positivity)) hR0
    _ = 3 * (4 * Q + 1) * ((D : ℝ) * R) := by ring
    _ ≤ 3 * (4 * Q + 1) * (A * Real.rpow q ((1 - paperDelta q B) * (D : ℝ))) :=
      mul_le_mul_of_nonneg_left (by simpa only [pow_one] using ha D) (by positivity)
    _ = _ := by ring

variable (K : Type*) [Field K] [Fintype K]

def goodModulus (n : ℕ) (g : Polynomial K) : Prop :=
  g.Monic ∧ Squarefree g ∧ 1 ≤ g.natDegree ∧ g.natDegree ≤ cutoff n

def unitResidues (g : Polynomial K) : Finset (Polynomial K) := by
  classical
  exact (residues K g.natDegree).filter (fun a => IsCoprime a g)

theorem unitResidues_nonempty (g : Polynomial K) (hg : 1 ≤ g.natDegree) :
    (unitResidues K g).Nonempty := by
  classical
  refine ⟨1, ?_⟩
  unfold unitResidues
  apply Finset.mem_filter.mpr
  refine ⟨(mem_residues_iff K _ _).mpr ?_, ?_⟩
  · intro k hk
    simp [Polynomial.coeff_one, show k ≠ 0 by omega]
  · exact isCoprime_one_left

theorem totient_ge_one (g : Polynomial K) (hg : 1 ≤ g.natDegree) :
    1 ≤ totient K g := by
  have hh : 1 ≤ (unitResidues K g).card := Finset.card_pos.mpr (unitResidues_nonempty K g hg)
  change 1 ≤ ((unitResidues K g).card : ℝ)
  exact_mod_cast hh

/-- Common complex extension trace difference indexed by n,g,a,b,s.
The geometry must identify this with the actual progression
difference over the degree-s extension, not merely choose a sequence
that satisfies a numerical bound. Only s=1 is used arithmetically here. -/
abbrev TraceFamily := ℕ → Polynomial K → Polynomial K → Polynomial K → ℕ → ℂ

def BaseTraceInput (F : TraceFamily K) : Prop :=
  ∀ n g a b, goodModulus K n g → IsCoprime a g → IsCoprime b g →
    F n g a b 1 = ((progression K n g a - progression K n g b : ℝ) : ℂ)

/-- Equation (4), with its constant allowed to depend on n,g,a,b,
but uniform in extension degree s. -/
def RootCoverInput (F : TraceFamily K) : Prop :=
  ∀ n g a b, goodModulus K n g → IsCoprime a g → IsCoprime b g →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℕ, 0 < s →
      ‖F n g a b s‖ ≤ C * (Real.rpow (fieldSize K) ((((n - g.natDegree : ℕ) : ℝ) + 1) / 2)) ^ s

/-- The signed unit-group trace expansion with multiplicity, after the
geometric Leray and Betti-number arguments. -/
def UnitGroupInput (F : TraceFamily K) : Prop :=
  ∀ n g a b, goodModulus K n g → IsCoprime a g → IsCoprime b g →
    ∃ (N : ℕ) (alpha coeff : Fin N → ℂ),
      N ≤ 2 ^ (n - g.natDegree + 5 * n + 2) ∧
      (∀ i, ‖coeff i‖ ≤ (n : ℝ)) ∧
      ∀ s : ℕ, 0 < s → F n g a b s =
        (Finset.univ : Finset (Fin N)).sum (fun i => coeff i * alpha i ^ s)

/-- Concrete omitted prime-power weight in the Euler-product mean. -/
def missingWeight (n : ℕ) (g : Polynomial K) : ℝ := by
  classical
  exact ((primeDivisors K g).filter (fun P => P.natDegree ∣ n)).sum
    (fun P => (P.natDegree : ℝ))

def MeanIdentityInput : Prop :=
  ∀ n g, goodModulus K n g →
    (unitResidues K g).sum (progression K n g) = fieldSize K ^ n - missingWeight K n g

def MissingWeightInput : Prop :=
  ∀ n g, goodModulus K n g → 0 ≤ missingWeight K n g ∧
    missingWeight K n g ≤ (g.natDegree : ℝ)

theorem pair_bound_of_trace_inputs (F : TraceFamily K)
    (hq : 0 < fieldSize K) (hbase : BaseTraceInput K F)
    (hroot : RootCoverInput K F) (hunit : UnitGroupInput K F)
    (n : ℕ) (g a b : Polynomial K) (hg : goodModulus K n g)
    (ha : IsCoprime a g) (hb : IsCoprime b g) :
    |progression K n g a - progression K n g b| ≤
      (n : ℝ) * 2 ^ (n - g.natDegree + 5 * n + 2) *
        Real.rpow (fieldSize K) ((((n - g.natDegree : ℕ) : ℝ) + 1) / 2) := by
  obtain ⟨C, hC, hr⟩ := hroot n g a b hg ha hb
  obtain ⟨N, alpha, coeff, hN, hc, hu⟩ := hunit n g a b hg ha hb
  have hcard : ((Finset.univ : Finset (Fin N)).card : ℝ) ≤
      (2 : ℝ) ^ (n - g.natDegree + 5 * n + 2) := by
    simp only [Finset.card_univ, Fintype.card_fin]
    exact_mod_cast hN
  have hh := progression_pair_bound (Finset.univ : Finset (Fin N)) alpha coeff
    (F n g a b) (fieldSize K) C (n - g.natDegree) n hq hC
    hr hu hcard (fun i _ => hc i)
  rw [hbase n g a b hg ha hb] at hh
  simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using hh

/-- Proposition 1 with the exact delta from the manuscript, conditional
on the five separately exposed inputs above. CharP links the threshold
parameter p to the field. No uniform progression estimate is assumed. -/
theorem proposition_one_of_inputs (p : ℕ) [CharP K p] (hp : 3 ≤ p)
    (hq : (paperBase p) ^ 2 < fieldSize K)
    (F : TraceFamily K) (hbase : BaseTraceInput K F)
    (hroot : RootCoverInput K F) (hunit : UnitGroupInput K F)
    (hmean : MeanIdentityInput K) (hmissing : MissingWeightInput K) :
    0 < paperDelta (fieldSize K) (paperBase p) ∧
      ShortProgression K (paperDelta (fieldSize K) (paperBase p)) := by
  classical
  have hB := paper_base_large p hp
  obtain ⟨hq1, hdelta, _, _⟩ := paper_delta_properties (fieldSize K) (paperBase p) hB hq
  have hq0 : 0 < fieldSize K := by linarith
  obtain ⟨A, hA, hrate⟩ := progression_rate (fieldSize K) (paperBase p) hB hq
  refine ⟨hdelta, A, hA, ?_⟩
  intro n g a hm hs hm1 hmJ ha
  have hg : goodModulus K n g := ⟨hm, hs, hm1, hmJ⟩
  have hD := short_dimension_slack n g.natDegree hmJ
  have hmn : g.natDegree ≤ n := by unfold cutoff at hmJ; omega
  have he := hmissing n g hg
  have hphi := totient_ge_one K g hm1
  have hpair : ∀ b ∈ unitResidues K g,
      |progression K n g a - progression K n g b| ≤
        (n : ℝ) * 2 ^ (n - g.natDegree + 5 * n + 2) *
          Real.rpow (fieldSize K) ((((n - g.natDegree : ℕ) : ℝ) + 1) / 2) := by
    intro b hb
    have hb' : IsCoprime b g := by
      unfold unitResidues at hb
      exact (Finset.mem_filter.mp hb).2
    exact pair_bound_of_trace_inputs K F hq0 hbase hroot hunit n g a b hg ha hb'
  have hmean' := mean_from_pairwise (unitResidues K g) (unitResidues_nonempty K g hm1)
    (progression K n g a) (fieldSize K ^ n) (missingWeight K n g) _
    (progression K n g) hpair (hmean n g hg) he.1
  change |progression K n g a - fieldSize K ^ n / totient K g| ≤
    _ + missingWeight K n g / totient K g at hmean'
  have hE : missingWeight K n g / totient K g ≤ (n : ℝ) := by
    calc
      _ ≤ missingWeight K n g := div_le_self he.1 hphi
      _ ≤ (g.natDegree : ℝ) := he.2
      _ ≤ _ := by exact_mod_cast hmn
  exact hmean'.trans ((add_le_add_right hE _).trans (hrate _ _ hD))

#print axioms paper_base_large
#print axioms paper_delta_properties
#print axioms multiplicity_envelope
#print axioms rate_identity
#print axioms progression_rate
#print axioms unitResidues_nonempty
#print axioms totient_ge_one
#print axioms pair_bound_of_trace_inputs
#print axioms proposition_one_of_inputs

end

end TwinGoldFqt
