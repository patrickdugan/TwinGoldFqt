import TwinGoldFqt.LongDivisor

/-! The actual derivative fibers of monic degree-d polynomials.
We use Mathlib's expand/contract maps in characteristic p. No
derivative dimension or fiber cardinality is an input. -/

namespace TwinGoldFqt

noncomputable section

/-- ceil(d/p) for p>0, including the zero-dimensional case. -/
def fiberDim (p d : ℕ) : ℕ :=
  if d = 0 then 0 else (d - 1) / p + 1

theorem lt_fiberDim_iff (p d k : ℕ) (hp : 0 < p) :
    k < fiberDim p d ↔ p * k < d := by
  by_cases hd : d = 0
  · simp [fiberDim, hd]
  · unfold fiberDim
    rw [if_neg hd, Nat.lt_succ_iff, Nat.le_div_iff_mul_le hp, Nat.mul_comm k p]
    omega

theorem fiberDim_bounds (p d : ℕ) (hp : 3 ≤ p) (hd : 0 < d) :
    1 ≤ fiberDim p d ∧ fiberDim p d ≤ d ∧ d ≤ p * fiberDim p d ∧
      (fiberDim p d : ℝ) ≤ (d : ℝ) / 3 + 1 := by
  have hp0 : 0 < p := by omega
  let t := fiberDim p d
  have ht : 0 < t := (lt_fiberDim_iff p d 0 hp0).2 (by simpa using hd)
  have htd : t ≤ d := by
    by_contra! h
    have hm := (lt_fiberDim_iff p d d hp0).1 h
    have hle : d ≤ p * d := by
      simpa using Nat.mul_le_mul_right d (show 1 ≤ p by omega)
    omega
  have hdt : d ≤ p * t := by
    by_contra! h
    have hh : t < t := (lt_fiberDim_iff p d t hp0).2 h
    exact (Nat.lt_irrefl _) hh
  have hlast : p * (t - 1) < d :=
    (lt_fiberDim_iff p d (t - 1) hp0).1 (by omega)
  have h3 : 3 * (t - 1) < d :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ hp) hlast
  have h3' : 3 * ((t - 1 : ℕ) : ℝ) < (d : ℝ) := by exact_mod_cast h3
  rw [Nat.cast_sub (show 1 ≤ t by omega)] at h3'
  push_cast at h3'
  refine ⟨by omega, htd, hdt, ?_⟩
  change (t : ℝ) ≤ (d : ℝ) / 3 + 1
  linarith

variable (K : Type*) [Field K] [Fintype K]

def derivativeKernel (d : ℕ) : Finset (Polynomial K) := by
  classical
  exact (residues K d).filter (fun f => Polynomial.derivative f = 0)

def expandedResidues (p d : ℕ) : Finset (Polynomial K) := by
  classical
  exact (residues K (fiberDim p d)).image (Polynomial.expand K p)

theorem derivative_kernel_image (p d : ℕ) [CharP K p] (hp : 0 < p) :
    derivativeKernel K d = expandedResidues K p d := by
  classical
  ext f
  unfold derivativeKernel expandedResidues
  rw [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨hf, hz⟩
    refine ⟨Polynomial.contract p f, ?_, Polynomial.expand_contract p hz hp.ne'⟩
    apply (mem_residues_iff K _ _).mpr
    intro k hk
    rw [Polynomial.coeff_contract hp.ne']
    apply (mem_residues_iff K d f).mp hf
    rw [Nat.mul_comm k p]
    exact le_of_not_gt (fun h => (not_lt_of_ge hk) ((lt_fiberDim_iff p d k hp).2 h))
  · rintro ⟨g, hg, rfl⟩
    constructor
    · apply (mem_residues_iff K d _).mpr
      intro k hk
      by_cases hdiv : p ∣ k
      · obtain ⟨l, rfl⟩ := hdiv
        rw [Polynomial.coeff_expand_mul' hp]
        apply (mem_residues_iff K _ g).mp hg
        exact le_of_not_gt (fun h => (not_lt_of_ge hk) ((lt_fiberDim_iff p d l hp).1 h))
      · rw [Polynomial.coeff_expand hp, if_neg hdiv]
    · rw [Polynomial.derivative_expand, CharP.cast_eq_zero (Polynomial K) p, zero_mul, mul_zero]

theorem derivative_kernel_card (p d : ℕ) [CharP K p] (hp : 0 < p) :
    (derivativeKernel K d).card = Fintype.card K ^ fiberDim p d := by
  classical
  rw [derivative_kernel_image K p d hp, expandedResidues, Finset.card_image_of_injective _
    (Polynomial.expand_injective hp), residues_card]

theorem residues_add (d : ℕ) (a b : Polynomial K)
    (ha : a ∈ residues K d) (hb : b ∈ residues K d) :
    a + b ∈ residues K d := by
  apply (mem_residues_iff K d _).mpr
  intro k hk
  rw [Polynomial.coeff_add, (mem_residues_iff K d a).mp ha k hk,
    (mem_residues_iff K d b).mp hb k hk, add_zero]

theorem residues_sub (d : ℕ) (a b : Polynomial K)
    (ha : a ∈ residues K d) (hb : b ∈ residues K d) :
    a - b ∈ residues K d := by
  apply (mem_residues_iff K d _).mpr
  intro k hk
  rw [Polynomial.coeff_sub, (mem_residues_iff K d a).mp ha k hk,
    (mem_residues_iff K d b).mp hb k hk, sub_zero]

theorem monics_add_residue (d : ℕ) (f a : Polynomial K)
    (hf : f ∈ monics K d) (ha : a ∈ residues K d) :
    f + a ∈ monics K d := by
  classical
  unfold monics at hf ⊢
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hf
  exact Finset.mem_image.mpr ⟨b + a, residues_add K d b a hb ha, by ring⟩

theorem monics_sub_residue (d : ℕ) (a b : Polynomial K)
    (ha : a ∈ monics K d) (hb : b ∈ monics K d) :
    a - b ∈ residues K d := by
  classical
  unfold monics at ha hb
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
  have he : (Polynomial.X ^ d + x) - (Polynomial.X ^ d + y) = x - y := by ring
  rw [he]
  exact residues_sub K d x y hx hy

def derivativeFiber (d : ℕ) (r : Polynomial K) : Finset (Polynomial K) := by
  classical
  exact (monics K d).filter (fun f => Polynomial.derivative f = r)

def derivativeValues (d : ℕ) : Finset (Polynomial K) := by
  classical
  exact (monics K d).image Polynomial.derivative

def translatedKernel (d : ℕ) (f : Polynomial K) : Finset (Polynomial K) := by
  classical
  exact (derivativeKernel K d).image (fun a => f + a)

/-- Every nonempty fiber is a translate of the actual kernel. -/
theorem derivative_fiber_translate (d : ℕ) (f : Polynomial K)
    (hf : f ∈ monics K d) :
    derivativeFiber K d (Polynomial.derivative f) = translatedKernel K d f := by
  classical
  ext g
  unfold derivativeFiber translatedKernel derivativeKernel
  rw [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨hg, hd⟩
    refine ⟨g - f, Finset.mem_filter.mpr ⟨monics_sub_residue K d g f hg hf, ?_⟩, by ring⟩
    rw [Polynomial.derivative_sub, hd, sub_self]
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨har, haz⟩ := Finset.mem_filter.mp ha
    exact ⟨monics_add_residue K d f a hf har, by rw [Polynomial.derivative_add, haz, add_zero]⟩

theorem derivative_fiber_card (p d : ℕ) [CharP K p] (hp : 0 < p)
    (r : Polynomial K) (hr : r ∈ derivativeValues K d) :
    (derivativeFiber K d r).card = Fintype.card K ^ fiberDim p d := by
  classical
  unfold derivativeValues at hr
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hr
  rw [derivative_fiber_translate K d f hf, translatedKernel, Finset.card_image_of_injective]
  · exact derivative_kernel_card K p d hp
  · intro a b h
    exact add_left_cancel h

/-- Exact number q^(d-t) of attainable derivatives. The proof
partitions the q^d monic polynomials into the q^t-sized fibers. -/
theorem derivative_values_card (p d : ℕ) [CharP K p] (hp : 3 ≤ p) :
    (derivativeValues K d).card = Fintype.card K ^ (d - fiberDim p d) := by
  classical
  let t := fiberDim p d
  have htd : t ≤ d := by
    by_cases hd : d = 0
    · simp [t, fiberDim, hd]
    · exact (fiberDim_bounds p d hp (Nat.pos_of_ne_zero hd)).2.1
  have hq : 0 < Fintype.card K := Fintype.card_pos
  have he : (Fintype.card K) ^ d = (derivativeValues K d).card * (Fintype.card K) ^ t := by
    calc
      _ = (monics K d).card := (monics_card K d).symm
      _ = (derivativeValues K d).sum (fun r => (derivativeFiber K d r).card) := by
        exact Finset.card_eq_sum_card_image Polynomial.derivative (monics K d)
      _ = (derivativeValues K d).sum (fun _ => Fintype.card K ^ t) := by
        apply Finset.sum_congr rfl
        intro r hr
        exact derivative_fiber_card K p d (by omega) r hr
      _ = _ := by simp [nsmul_eq_mul]
  have hpow : Fintype.card K ^ d = Fintype.card K ^ (d - t) * Fintype.card K ^ t := by
    rw [← pow_add, Nat.sub_add_cancel htd]
  exact Nat.eq_of_mul_eq_mul_right (pow_pos hq t) (he.symm.trans hpow)

#print axioms lt_fiberDim_iff
#print axioms fiberDim_bounds
#print axioms derivative_kernel_image
#print axioms derivative_kernel_card
#print axioms derivative_fiber_translate
#print axioms derivative_fiber_card
#print axioms derivative_values_card


/-- Exact weighted partition of the actual W-sum by its derivative,
for arbitrary weights, including the two affine Möbius weights. -/
theorem derivative_weighted_partition (d : ℕ) (w : Polynomial K → ℝ) :
    (monics K d).sum w =
      ∑ r ∈ derivativeValues K d, (derivativeFiber K d r).sum w := by
  classical
  symm
  unfold derivativeFiber
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro W hW
  have hr : W.derivative ∈ derivativeValues K d :=
    Finset.mem_image.mpr ⟨W,hW,rfl⟩
  rw [Finset.sum_eq_single W.derivative]
  · simp
  · intro r _ hne
    exact if_neg (Ne.symm hne)
  · intro hn
    exact (hn hr).elim

/-- Normalization by q^t uses the actual kernel dimension, without
assuming any character or cohomology array. -/
theorem derivative_normalized_partition (p d : ℕ) [CharP K p]
    (w : Polynomial K → ℝ) :
    (monics K d).sum w =
      fieldSize K ^ fiberDim p d * ∑ r ∈ derivativeValues K d,
        (derivativeFiber K d r).sum w / fieldSize K ^ fiberDim p d := by
  have hq : 0 < fieldSize K := by
    unfold fieldSize
    exact_mod_cast (Fintype.card_pos (α := K))
  have hz : fieldSize K ^ fiberDim p d ≠ 0 := pow_ne_zero _ hq.ne'
  rw [derivative_weighted_partition K d w,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  field_simp

#print axioms derivative_weighted_partition
#print axioms derivative_normalized_partition

end
end TwinGoldFqt
