import TwinGoldFqt.MissingWeight

/-!
Finite-dimensional consequences of the geometric inputs on pp. 2–3.
These records are a specification for trace data, not a definition of
etale cohomology. A realization must supply actual Frobenius spectra
(including multiplicities), the trace formula, the boundary comparison,
the weight theorem, Leray dimensions and the quadric estimate.
-/

namespace TwinGoldFqt

noncomputable section

structure TracePacket where
  count : ℕ
  eigen : Fin count → ℂ
  coeff : Fin count → ℂ

def TracePacket.eval (T : TracePacket) (s : ℕ) : ℂ :=
  ∑ i : Fin T.count, T.coeff i * T.eigen i ^ s

theorem TracePacket.eval_bound (T : TracePacket) (R : ℝ) (hR : 0 ≤ R)
    (hc : ∀ i, ‖T.coeff i‖ ≤ 1) (hw : ∀ i, ‖T.eigen i‖ ≤ R) (s : ℕ) :
    ‖T.eval s‖ ≤ (T.count : ℝ) * R ^ s := by
  classical
  unfold TracePacket.eval
  calc
    _ ≤ ∑ i : Fin T.count, ‖T.coeff i * T.eigen i ^ s‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin T.count, R ^ s := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul, norm_pow]
      calc
        _ ≤ 1 * ‖T.eigen i‖ ^ s :=
          mul_le_mul_of_nonneg_right (hc i) (by positivity)
        _ ≤ R ^ s := by
          rw [one_mul]
          exact pow_le_pow_left₀ (norm_nonneg _) (hw i) _
    _ = _ := by simp [nsmul_eq_mul]

/-- In a common filtration, trace additivity and agreement of the
quotient traces imply equality of total traces. This is the numerical
step after geometric monodromy invariance of the boundary quotients. -/
theorem trace_filtration_agreement {ι : Type*} (s : Finset ι)
    (a b : ι → ℂ) (A B : ℂ)
    (ha : A = s.sum a) (hb : B = s.sum b)
    (hquot : ∀ i ∈ s, a i = b i) : A = B := by
  rw [ha, hb]
  exact Finset.sum_congr rfl hquot

/-- Concatenation of the two signed expansions, without assuming
distinct eigenvalues or equal ranks. -/
def TracePacket.diff (A B : TracePacket) : TracePacket :=
  ⟨A.count + B.count, Fin.append A.eigen B.eigen,
    Fin.append A.coeff (fun i => -B.coeff i)⟩

theorem TracePacket.diff_eval (A B : TracePacket) (s : ℕ) :
    (A.diff B).eval s = A.eval s - B.eval s := by
  unfold TracePacket.diff TracePacket.eval
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, neg_mul, Finset.sum_neg_distrib]
  rw [sub_eq_add_neg]

theorem TracePacket.diff_coeff (A B : TracePacket) (M : ℝ)
    (ha : ∀ i, ‖A.coeff i‖ ≤ M) (hb : ∀ i, ‖B.coeff i‖ ≤ M) :
    ∀ i, ‖(A.diff B).coeff i‖ ≤ M := by
  change ∀ i, ‖Fin.append A.coeff (fun j => -B.coeff j) i‖ ≤ M
  apply Fin.addCases
  · intro i
    simpa only [Fin.append_left] using ha i
  · intro i
    simpa only [Fin.append_right, norm_neg] using hb i

variable (K : Type*) [Field K] [Fintype K]

/-- Arithmetic progression sums over extension fields are the intended
realization of S. Their actual arithmetic construction is still open. -/
abbrev ResidueTrace := ℕ → Polynomial K → Polynomial K → ℕ → ℂ

def differenceTrace (S : ResidueTrace K) : TraceFamily K :=
  fun n g a b s => S n g a s - S n g b s

def ResidueBaseIdentity (S : ResidueTrace K) : Prop :=
  ∀ n g a, goodModulus K n g → IsCoprime a g →
    S n g a 1 = (progression K n g a : ℂ)

theorem baseTrace_of_residue (S : ResidueTrace K) (h : ResidueBaseIdentity K S) :
    BaseTraceInput K (differenceTrace K S) := by
  intro n g a b hg ha hb
  unfold differenceTrace
  rw [h n g a hg ha, h n g b hg hb, Complex.ofReal_sub]

/-- The low packet is the signed trace from degrees i <= D+1.
The high trace comes from all remaining compact-support degrees. -/
structure RootTraceData (K : Type*) [Field K] where
  low : ℕ → Polynomial K → Polynomial K → TracePacket
  high : ℕ → Polynomial K → Polynomial K → ℕ → ℂ

def RootTraceFormula (S : ResidueTrace K) (T : RootTraceData K) : Prop :=
  ∀ n g a, goodModulus K n g → IsCoprime a g → ∀ s : ℕ, 0 < s →
    S n g a s = (T.low n g a).eval s + T.high n g a s

/-- Deligne weight bound for the low-degree packet. The root
permutation twist must commute with Frobenius and have finite order;
these geometric facts justify the same bound for the twisted trace. -/
def RootLowWeights (T : RootTraceData K) : Prop :=
  ∀ n g a, goodModulus K n g → IsCoprime a g →
    (∀ i, ‖(T.low n g a).coeff i‖ ≤ 1) ∧
    ∀ i, ‖(T.low n g a).eigen i‖ ≤
      Real.rpow (fieldSize K) ((((n - g.natDegree : ℕ) : ℝ) + 1) / 2)

/-- Output of the boundary-stratification, Artin vanishing,
localization and monodromy argument. Equality is required for every
positive extension degree, independently of the low weight bound. -/
def BoundaryHighComparison (T : RootTraceData K) : Prop :=
  ∀ n g a b, goodModulus K n g → IsCoprime a g → IsCoprime b g →
    ∀ s : ℕ, 0 < s → T.high n g a s = T.high n g b s

theorem rootCover_of_geometric_inputs (S : ResidueTrace K) (T : RootTraceData K)
    (hq : 0 < fieldSize K) (hf : RootTraceFormula K S T)
    (hw : RootLowWeights K T) (hh : BoundaryHighComparison K T) :
    RootCoverInput K (differenceTrace K S) := by
  intro n g a b hg ha hb
  let A := T.low n g a
  let B := T.low n g b
  let R := Real.rpow (fieldSize K) ((((n - g.natDegree : ℕ) : ℝ) + 1) / 2)
  have hR : 0 ≤ R := (Real.rpow_pos_of_pos hq _).le
  obtain ⟨hca, hwa⟩ := hw n g a hg ha
  obtain ⟨hcb, hwb⟩ := hw n g b hg hb
  refine ⟨(A.count : ℝ) + (B.count : ℝ), by positivity, ?_⟩
  intro s hs
  have he : differenceTrace K S n g a b s = A.eval s - B.eval s := by
    unfold differenceTrace
    rw [hf n g a hg ha s hs, hf n g b hg hb s hs, hh n g a b hg ha hb s hs]
    change A.eval s + _ - (B.eval s + _) = _
    ring
  rw [he]
  change ‖A.eval s - B.eval s‖ ≤ ((A.count : ℝ) + (B.count : ℝ)) * R ^ s
  calc
    _ ≤ ‖A.eval s‖ + ‖B.eval s‖ := norm_sub_le _ _
    _ ≤ (A.count : ℝ) * R ^ s + (B.count : ℝ) * R ^ s :=
      add_le_add (A.eval_bound R hR hca hwa s) (B.eval_bound R hR hcb hwb s)
    _ = _ := by ring

/-- The unit-group packet contains the signed j-weighted trace terms
from the Leray E2 page. Its count includes multiplicities. -/
structure UnitTraceData (K : Type*) [Field K] where
  packet : ℕ → Polynomial K → Polynomial K → TracePacket
  betti : ℕ → Polynomial K → Polynomial K → ℕ

def UnitTraceFormula (S : ResidueTrace K) (T : UnitTraceData K) : Prop :=
  ∀ n g a, goodModulus K n g → IsCoprime a g → ∀ s : ℕ, 0 < s →
    S n g a s = (T.packet n g a).eval s

def UnitCoefficientBound (T : UnitTraceData K) : Prop :=
  ∀ n g a, goodModulus K n g → IsCoprime a g →
    ∀ i, ‖(T.packet n g a).coeff i‖ ≤ (n : ℝ)

/-- The dimension consequence of degeneration of the compactly
supported Leray spectral sequence via the unit power map. -/
def LerayMultiplicity (T : UnitTraceData K) : Prop :=
  ∀ n g a, goodModulus K n g → IsCoprime a g →
    (T.packet n g a).count ≤ T.betti n g a

/-- Lemma 2 applied to the smooth Bezout presentation of the unit group,
with r = 2n and ambient dimension N = D+3n. -/
def QuadricBettiInput (T : UnitTraceData K) : Prop :=
  ∀ n g a, goodModulus K n g → IsCoprime a g →
    T.betti n g a ≤ 2 ^ (2 * n) *
      Nat.choose (n - g.natDegree + 3 * n + 1) (2 * n + 1)

theorem unitGroup_of_geometric_inputs (S : ResidueTrace K) (T : UnitTraceData K)
    (hf : UnitTraceFormula K S T) (hc : UnitCoefficientBound K T)
    (hl : LerayMultiplicity K T) (hq : QuadricBettiInput K T) :
    UnitGroupInput K (differenceTrace K S) := by
  intro n g a b hg ha hb
  let A := T.packet n g a
  let B := T.packet n g b
  let C := A.diff B
  let D := n - g.natDegree
  have ha' : A.count ≤ 2 ^ (D + 5 * n + 1) :=
    (hl n g a hg ha).trans ((hq n g a hg ha).trans (unit_group_betti_bound D n))
  have hb' : B.count ≤ 2 ^ (D + 5 * n + 1) :=
    (hl n g b hg hb).trans ((hq n g b hg hb).trans (unit_group_betti_bound D n))
  refine ⟨C.count, C.eigen, C.coeff, ?_, ?_, ?_⟩
  · change A.count + B.count ≤ 2 ^ (D + 5 * n + 2)
    calc
      _ ≤ 2 ^ (D + 5 * n + 1) + 2 ^ (D + 5 * n + 1) := Nat.add_le_add ha' hb'
      _ = _ := by rw [show D + 5 * n + 2 = (D + 5 * n + 1) + 1 by omega, pow_succ]; omega
  · exact A.diff_coeff B _ (hc n g a hg ha) (hc n g b hg hb)
  · intro s hs
    change differenceTrace K S n g a b s = C.eval s
    unfold differenceTrace
    rw [hf n g a hg ha s hs, hf n g b hg hb s hs]
    exact (A.diff_eval B s).symm

/-- Explicit audit boundary for the exact-rate result: independently
specified geometric inputs plus the arithmetic base and mean identities. -/
theorem proposition_one_from_geometric_inputs (p : ℕ) [CharP K p]
    (hfield : FieldSizeHypothesis K p)
    (S : ResidueTrace K) (R : RootTraceData K) (U : UnitTraceData K)
    (hbase : ResidueBaseIdentity K S) (hr : RootTraceFormula K S R)
    (hw : RootLowWeights K R) (hh : BoundaryHighComparison K R)
    (hu : UnitTraceFormula K S U) (hc : UnitCoefficientBound K U)
    (hl : LerayMultiplicity K U) (hq : QuadricBettiInput K U)
    (hm : MeanIdentityInput K) :
    0 < paperDelta (fieldSize K) (paperBase p) ∧
      ShortProgression K (paperDelta (fieldSize K) (paperBase p)) := by
  have hq0 : 0 < fieldSize K := by
    have h := hfield.2.2
    have hnonneg : 0 ≤ (600 * Real.exp 1 * (p : ℝ)) ^ 2 := sq_nonneg _
    linarith
  exact proposition_one_conditional K p hfield (differenceTrace K S)
    (baseTrace_of_residue K S hbase)
    (rootCover_of_geometric_inputs K S R hq0 hr hw hh)
    (unitGroup_of_geometric_inputs K S U hu hc hl hq) hm

#print axioms TracePacket.eval_bound
#print axioms trace_filtration_agreement
#print axioms TracePacket.diff_eval
#print axioms TracePacket.diff_coeff
#print axioms baseTrace_of_residue
#print axioms rootCover_of_geometric_inputs
#print axioms unitGroup_of_geometric_inputs
#print axioms proposition_one_from_geometric_inputs

end

end TwinGoldFqt
