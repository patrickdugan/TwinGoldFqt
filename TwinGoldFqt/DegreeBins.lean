import TwinGoldFqt.CRTCounting

/-!
The second counting step of Section 5: use the monic count for A
and the uniform subexponential factor bounds to obtain degreeCount
at the precise allowance n/4800 in LongFiberValid. The representation
of each actual derivative by a squarefree part is an explicit input.
-/
namespace TwinGoldFqt

noncomputable section

variable (K : Type*) [Field K] [Fintype K]

def partClass (S : Finset (Polynomial K))
    (part : Polynomial K → Polynomial K) (A : Polynomial K) :
    Finset (Polynomial K) := by
  classical
  exact S.filter (fun r => part r = A)

def degreeBin (S : Finset (Polynomial K))
    (part : Polynomial K → Polynomial K) (nu : ℕ) :
    Finset (Polynomial K) := by
  classical
  exact S.filter (fun r => (part r).natDegree = nu)

/-- A representation of the actual derivative set by its monic
squarefree part, together with the fixed-A factorization data. -/
structure DegreeBinData (Q H V : Polynomial K) (d : ℕ)
    (S : Finset (Polynomial K)) where
  part : Polynomial K → Polynomial K
  monicPart : ∀ r ∈ S, (part r).Monic
  fixed : ∀ A : Polynomial K, FixedAData K Q H A V d (partClass K S part A)

theorem degree_bin_card (Q H V : Polynomial K) (hQ : Q.Monic)
    (F : PrimePowerFactorization K Q) (d nu : ℕ) (S : Finset (Polynomial K))
    (D : DegreeBinData K Q H V d S) :
    (degreeBin K S D.part nu).card ≤ Fintype.card K ^ nu *
      (Fintype.card K * 2 ^ (primeDivisors K H).card *
      (2 ^ (primeDivisors K Q).card * Fintype.card K ^ (d/2+1))) := by
  classical
  let U := degreeBin K S D.part nu
  let N := Fintype.card K * 2 ^ (primeDivisors K H).card *
    (2 ^ (primeDivisors K Q).card * Fintype.card K ^ (d/2+1))
  have hm : ∀ r ∈ U, D.part r ∈ monics K nu := by
    intro r hr
    have hh := Finset.mem_filter.mp hr
    exact (mem_monics_iff K _ _).mpr ⟨D.monicPart r hh.1,hh.2⟩
  have hc : ∀ A ∈ monics K nu, (U.filter (fun r => D.part r = A)).card ≤ N := by
    intro A hA
    have hsub : U.filter (fun r => D.part r = A) ⊆ partClass K S D.part A := by
      intro r hr
      have hh := Finset.mem_filter.mp hr
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hh.1).1,hh.2⟩
    exact (Finset.card_le_card hsub).trans
      (fixed_A_count K Q H A V hQ F d (partClass K S D.part A) (D.fixed A))
  have hh := finite_label_count U (monics K nu) D.part N hm hc
  rw [monics_card] at hh
  exact hh

/-- The full numeric degree-bin estimate, with an arbitrarily small
prescribed uniform loss. Both exceptional factors are charged to the
same eta, and the two extra factors q are absorbed in the constant. -/
theorem degree_bin_uniform (eta : ℝ) (heta : 0 < eta) (hq : 2 ≤ fieldSize K) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (n d nu : ℕ) (Q H V : Polynomial K)
      (hQ : Q.Monic), H ≠ 0 → Q.natDegree ≤ 2*n → H.natDegree ≤ 2*n →
      ∀ (F : PrimePowerFactorization K Q) (S : Finset (Polynomial K))
        (D : DegreeBinData K Q H V d S),
      ((degreeBin K S D.part nu).card : ℝ) ≤
        A * qpow (fieldSize K) ((d : ℝ)/2 + eta*(n : ℝ) + (nu : ℝ)) := by
  let q := fieldSize K
  have hq0 : 0 < q := by dsimp [q]; linarith
  have hq1 : 1 ≤ q := by dsimp [q]; linarith
  obtain ⟨C,hC,hc⟩ := two_prime_counts_uniform K eta heta hq
  refine ⟨q^2*C, by positivity, ?_⟩
  intro n d nu Q H V hQ hH hdegQ hdegH F S D
  have hn := degree_bin_card K Q H V hQ F d nu S D
  have hb : ((degreeBin K S D.part nu).card : ℝ) ≤
      q^nu * (q * 2^(primeDivisors K H).card *
        (2^(primeDivisors K Q).card * q^(d/2+1))) := by
    dsimp [q,fieldSize]
    exact_mod_cast hn
  have hf := hc n H Q hH hQ.ne_zero hdegH hdegQ
  have hhalf : ((d/2 : ℕ) : ℝ) ≤ (d : ℝ)/2 := by
    have hh : (d / 2)*2 ≤ d := Nat.div_mul_le_self _ _
    have hh' : ((d/2 : ℕ) : ℝ)*2 ≤ (d : ℝ) := by exact_mod_cast hh
    linarith
  have hpow : q^(d/2+1) ≤ qpow q ((d : ℝ)/2+1) := by
    rw [← qpow_nat q (d/2+1), Nat.cast_add, Nat.cast_one]
    exact qpow_mono q hq1 (by linarith)
  calc
    _ ≤ q^nu * (q * 2^(primeDivisors K H).card *
        (2^(primeDivisors K Q).card * q^(d/2+1))) := hb
    _ = (q^nu*q)*((2 : ℝ)^(primeDivisors K H).card *
        2^(primeDivisors K Q).card)*q^(d/2+1) := by ring
    _ ≤ (q^nu*q)*(C*qpow q (eta*(n : ℝ)))*q^(d/2+1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf (by positivity))
        (pow_nonneg hq0.le _)
    _ ≤ (q^nu*q)*(C*qpow q (eta*(n : ℝ)))*qpow q ((d : ℝ)/2+1) :=
      mul_le_mul_of_nonneg_left hpow
        (mul_nonneg (mul_nonneg (pow_nonneg hq0.le _) hq0.le)
          (mul_nonneg hC (qpow_nonneg q _ hq0.le)))
    _ = (q^2*C) * qpow q ((d : ℝ)/2+eta*(n : ℝ)+(nu : ℝ)) := by
      have hqone : qpow q 1 = q := Real.rpow_one q
      have hh : qpow q ((d : ℝ)/2+eta*(n : ℝ)+(nu : ℝ)) =
          qpow q ((d : ℝ)/2) * qpow q (eta*(n : ℝ)) * q^nu := by
        rw [qpow_add q _ _ hq0, qpow_add q ((d : ℝ)/2) _ hq0, qpow_nat q nu]
      rw [hh, qpow_add q _ _ hq0,hqone]
      ring

/-- Transfer the actual derivative count to the abstract packet
indices. Each packet index must correspond to a distinct derivative. -/
theorem packet_fiber_count (p d : ℕ) [CharP K p] (hp : 3 ≤ p)
    (F : LongFiberPacket) (r : Fin F.count → Polynomial K)
    (hinj : Function.Injective r) (hatt : ∀ i, r i ∈ derivativeValues K d)
    (ht : F.t = fiberDim p d) :
    (F.count : ℝ) ≤ (fieldSize K)^(d-F.t) := by
  classical
  have hsub : (Finset.univ : Finset (Fin F.count)).image r ⊆ derivativeValues K d := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
    exact hatt i
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
    derivative_values_card K p d hp,← ht] at hc
  unfold fieldSize
  exact_mod_cast hc

theorem packet_degree_count_of_bin (F : LongFiberPacket) (r : Fin F.count → Polynomial K)
    (hinj : Function.Injective r) (S : Finset (Polynomial K))
    (hatt : ∀ i, r i ∈ S) (part : Polynomial K → Polynomial K)
    (hpart : ∀ i, F.degreeA i = (part (r i)).natDegree)
    (nu : ℕ) :
    ((Finset.univ : Finset (Fin F.count)).filter
        (fun i => F.degreeA i = nu)).card ≤ (degreeBin K S part nu).card := by
  classical
  apply Finset.card_le_card_of_injOn r
  · intro i hi
    unfold degreeBin
    exact Finset.mem_filter.mpr ⟨hatt i,(hpart i).symm.trans (Finset.mem_filter.mp hi).2⟩
  · exact hinj.injOn

/-- This supplies exactly the degreeCount field of LongFiberValid
from explicit arithmetic representation data, uniformly in all
n,d,Q,H,V and packet indices. -/
theorem packet_degree_count_uniform (hq : 2 ≤ fieldSize K) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (n d nu : ℕ) (Q H V : Polynomial K)
      (hQ : Q.Monic), H ≠ 0 → Q.natDegree ≤ 2*n → H.natDegree ≤ 2*n →
      ∀ (Qfac : PrimePowerFactorization K Q) (S : Finset (Polynomial K))
        (D : DegreeBinData K Q H V d S) (F : LongFiberPacket)
        (r : Fin F.count → Polynomial K),
        Function.Injective r → (∀ i, r i ∈ S) →
        (∀ i, F.degreeA i = (D.part (r i)).natDegree) →
        (((Finset.univ : Finset (Fin F.count)).filter
          (fun i => F.degreeA i = nu)).card : ℝ) ≤
          A * qpow (fieldSize K) ((d : ℝ)/2 + (n : ℝ)/4800 + (nu : ℝ)) := by
  obtain ⟨A,hA,ha⟩ := degree_bin_uniform K (1/4800) (by norm_num) hq
  refine ⟨A,hA,?_⟩
  intro n d nu Q H V hQ hH hdQ hdH Qfac S D F r hinj hatt hpart
  have hc := packet_degree_count_of_bin K F r hinj S hatt D.part hpart nu
  have hc' : (((Finset.univ : Finset (Fin F.count)).filter
      (fun i => F.degreeA i = nu)).card : ℝ) ≤ (degreeBin K S D.part nu).card := by
    exact_mod_cast hc
  have hh := ha n d nu Q H V hQ hH hdQ hdH Qfac S D
  rw [show (1/4800 : ℝ)*(n : ℝ) = (n : ℝ)/4800 by ring] at hh
  exact hc'.trans hh

#print axioms degree_bin_card
#print axioms degree_bin_uniform
#print axioms packet_fiber_count
#print axioms packet_degree_count_of_bin
#print axioms packet_degree_count_uniform

end
end TwinGoldFqt
