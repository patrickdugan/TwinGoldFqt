import Mathlib
import TwinGoldFqt.Bounds

/-!
Concrete polynomial arithmetic statement and conditional assembly.
The proof inputs remain explicit hypotheses. In particular, no
cohomological result or uniform error estimate is declared as an axiom.
-/

namespace TwinGoldFqt

noncomputable section

variable (K : Type*) [Field K] [Fintype K]

/-- Every polynomial of degree strictly below n, including zero. -/
def lowPoly (n : ℕ) (a : Fin n → K) : Polynomial K :=
  (Finset.univ : Finset (Fin n)).sum
    (fun i => Polynomial.C (a i) * Polynomial.X ^ (i : ℕ))

def residues (n : ℕ) : Finset (Polynomial K) := by
  classical
  exact (Finset.univ : Finset (Fin n → K)).image (lowPoly K n)

/-- Monic degree-n polynomials via their lower coefficients. -/
def monics (n : ℕ) : Finset (Polynomial K) := by
  classical
  exact (residues K n).image (fun f => Polynomial.X ^ n + f)

def primeDivisors (f : Polynomial K) : Finset (Polynomial K) := by
  classical
  exact (Finset.range (f.natDegree + 1)).biUnion
    (fun d => (monics K d).filter (fun P => Irreducible P ∧ P ∣ f))

def vonMangoldt (f : Polynomial K) : ℝ := by
  classical
  exact (primeDivisors K f).sum (fun P =>
    if ∃ e : ℕ, 0 < e ∧ P ^ e = f then (P.natDegree : ℝ) else 0)

def mobius (f : Polynomial K) : ℝ := by
  classical
  exact if f ≠ 0 ∧ Squarefree f then
    (-1 : ℝ) ^ (primeDivisors K f).card else 0

def totient (g : Polynomial K) : ℝ := by
  classical
  exact (((residues K g.natDegree).filter (fun a => IsCoprime a g)).card : ℝ)

def fieldSize : ℝ := Fintype.card K

def primeNorm (P : Polynomial K) : ℝ := fieldSize K ^ P.natDegree

def singularFactor (h P : Polynomial K) : ℝ := by
  classical
  exact if P.Monic ∧ Irreducible P then
    if P ∣ h then 1 / (1 - 1 / primeNorm K P)
    else 1 - 1 / (primeNorm K P - 1) ^ 2
  else 1

/-- Convergence of this product and its interpretation are outstanding
obligations. The proof assembly uses the explicit Euler-tail input. -/
def singularSeries (h : Polynomial K) : ℝ :=
  ∏' P : Polynomial K, singularFactor K h P

def correlation (n : ℕ) (h : Polynomial K) : ℝ :=
  (monics K n).sum (fun F => vonMangoldt K F * vonMangoldt K (F + h))

def pairCount (n : ℕ) (h : Polynomial K) : ℝ := by
  classical
  exact (((monics K n).filter (fun F => Irreducible F ∧ Irreducible (F + h))).card : ℝ)

def admissible (n : ℕ) (h : Polynomial K) : Prop :=
  h ≠ 0 ∧ h.natDegree < n

def progression (n : ℕ) (g a : Polynomial K) : ℝ := by
  classical
  exact ((monics K n).filter (fun F => g ∣ F - a)).sum (vonMangoldt K)

def coprimeMonics (n : ℕ) (h : Polynomial K) : Finset (Polynomial K) := by
  classical
  exact (monics K n).filter (fun F => IsCoprime F h)

def divisorTerm (n j : ℕ) (h : Polynomial K) : ℝ :=
  -(j : ℝ) * (coprimeMonics K j h).sum (fun C =>
    mobius K C * (coprimeMonics K (n - j) h).sum
      (fun B => vonMangoldt K (h + C * B)))

def shortPart (n : ℕ) (h : Polynomial K) : ℝ :=
  (Finset.range (cutoff n + 1)).sum (fun j => divisorTerm K n j h)

def longPart (n : ℕ) (h : Polynomial K) : ℝ :=
  ((Finset.range (n + 1)).filter (fun j => cutoff n < j)).sum
    (fun j => divisorTerm K n j h)

def shortMain (n : ℕ) (h : Polynomial K) : ℝ :=
  -(fieldSize K ^ n) * (Finset.range (cutoff n + 1)).sum (fun j =>
    (j : ℝ) * (coprimeMonics K j h).sum (fun C => mobius K C / totient K C))

def mainTerm (n : ℕ) (h : Polynomial K) : ℝ :=
  singularSeries K h * fieldSize K ^ n

def rate (c : ℝ) (n : ℕ) : ℝ :=
  Real.rpow (fieldSize K) ((1 - c) * (n : ℝ))

/-- Uniform in both n and the shift; the field and c are fixed. -/
def UniformBound (E : ℕ → Polynomial K → ℝ) (c : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n h, admissible K n h →
    |E n h| ≤ C * rate K c n

/-- Numerical field-size hypothesis; CharP K p must be supplied separately
when stating the geometric inputs over K. -/
def FieldSizeHypothesis (p : ℕ) : Prop :=
  Nat.Prime p ∧ Odd p ∧ (600 * Real.exp 1 * (p : ℝ)) ^ 2 < fieldSize K

/-- Proposition 1's full uniform progression estimate (an open input
to this first audit). The caller supplies positive delta and, for the
paper's value, delta = log_q(sqrt q/(600 e p))/2. -/
def ShortProgression (delta : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (g a : Polynomial K),
    g.Monic → Squarefree g → 1 ≤ g.natDegree →
    g.natDegree ≤ cutoff n → IsCoprime a g →
    |progression K n g a - fieldSize K ^ n / totient K g| ≤
      C * Real.rpow (fieldSize K) ((1 - delta) * ((n - g.natDegree : ℕ) : ℝ))

/-- Proposition 2 as written, before absorbing the n^4 factor. -/
def LongDivisorEstimate (c1 : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n h, admissible K n h →
    |longPart K n h| ≤ C * (n : ℝ) ^ 4 * rate K c1 n

/-- Explicit top-level proposition in the paper, with the big-O
constant quantified uniformly over all admissible shifts. -/
def TheoremOne : Prop :=
  ∃ c : ℝ, 0 < c ∧
    UniformBound K (fun n h => correlation K n h - mainTerm K n h) c

/-- Section 1: assemble the disjoint short/long split and the three
uniform errors. The hypotheses are the outputs of distinct steps,
after choosing a common smaller positive exponent c. -/
theorem assemble (c : ℝ)
    (hsplit : ∀ n h, admissible K n h →
      correlation K n h = shortPart K n h + longPart K n h)
    (hshort : UniformBound K (fun n h => shortPart K n h - shortMain K n h) c)
    (hlong : UniformBound K (longPart K) c)
    (heuler : UniformBound K (fun n h => shortMain K n h - mainTerm K n h) c) :
    UniformBound K (fun n h => correlation K n h - mainTerm K n h) c := by
  obtain ⟨A, hA, hsa⟩ := hshort
  obtain ⟨B, hB, hla⟩ := hlong
  obtain ⟨C, hC, hea⟩ := heuler
  refine ⟨A + B + C, by positivity, ?_⟩
  intro n h hh
  change |correlation K n h - mainTerm K n h| ≤ (A + B + C) * rate K c n
  rw [hsplit n h hh]
  calc
    |shortPart K n h + longPart K n h - mainTerm K n h| =
        |(shortPart K n h - shortMain K n h) + longPart K n h +
          (shortMain K n h - mainTerm K n h)| := by congr 1 <;> ring
    _ ≤ |shortPart K n h - shortMain K n h| + |longPart K n h| +
        |shortMain K n h - mainTerm K n h| :=
      (abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)
    _ ≤ A * rate K c n + B * rate K c n + C * rate K c n :=
      add_le_add (add_le_add (hsa n h hh) (hla n h hh)) (hea n h hh)
    _ = _ := by ring

theorem theorem_one_of_inputs (c : ℝ) (hc : 0 < c)
    (hsplit : ∀ n h, admissible K n h →
      correlation K n h = shortPart K n h + longPart K n h)
    (hshort : UniformBound K (fun n h => shortPart K n h - shortMain K n h) c)
    (hlong : UniformBound K (longPart K) c)
    (heuler : UniformBound K (fun n h => shortMain K n h - mainTerm K n h) c) :
    TheoremOne K :=
  ⟨c, hc, assemble K c hsplit hshort hlong heuler⟩

/-- The last-page conversion, in a weighted form (avoids division by
n^2). Input hpower is the proper-prime-power error after absorption. -/
theorem weighted_pair_count_of_inputs (c : ℝ)
    (hcorr : UniformBound K (fun n h => correlation K n h - mainTerm K n h) c)
    (hpower : UniformBound K
      (fun n h => (n : ℝ) ^ 2 * pairCount K n h - correlation K n h) c) :
    UniformBound K (fun n h => (n : ℝ) ^ 2 * pairCount K n h - mainTerm K n h) c := by
  obtain ⟨A, hA, hca⟩ := hcorr
  obtain ⟨B, hB, hpa⟩ := hpower
  refine ⟨A + B, by positivity, ?_⟩
  intro n h hh
  change |(n : ℝ) ^ 2 * pairCount K n h - mainTerm K n h| ≤
    (A + B) * rate K c n
  calc
    _ = |((n : ℝ) ^ 2 * pairCount K n h - correlation K n h) +
        (correlation K n h - mainTerm K n h)| := by congr 1 <;> ring
    _ ≤ _ := (abs_add_le _ _).trans (by
      have h := add_le_add (hpa n h hh) (hca n h hh)
      convert h using 1 <;> ring)

#print axioms theorem_one_of_inputs
#print axioms weighted_pair_count_of_inputs

end

end TwinGoldFqt
