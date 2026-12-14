import TwinGoldFqt.ExpansionAssembly
import LeanEval.Chowla.ChowlaDraft.PrimeProgressionBound
import LeanEval.Chowla.ChowlaDraft.ReciprocalCancellation
import LeanEval.Chowla.ChowlaDraft.ShortInterval.NormCharacter
import LeanEval.Chowla.ChowlaDraft.ShortInterval.NormPolynomial

/-! Optional cross-project check against LeanEval-solutions 88fe48fb.
The only additional input to the final theorem is the restricted Betti estimate. -/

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

/-! A purely finite expansion suffices on each remaining long box.
Fixing the overlap costs q^b pieces, each of dimension at most t-b.
A large deletion is bounded by its cardinality. Otherwise the term
must be an actual shifted primitive sum with a bounded multiplier. -/
namespace TwinGoldFqt
noncomputable section
open ChowlaAndTwinPrimeOverFqT Polynomial
open scoped Classical
variable (K : Type*) [Field K] [Fintype K]

def PrimitivePiece (n d t b : ℕ) (x : ℝ) : Prop :=
  |x| ≤ fieldSize K ^ (t-b-t/100) ∨
  ∃ (E : K[X]) (hm : E.Monic) (hs : Squarefree E)
    (χ : MulChar (K[X] ⧸ Ideal.span {E}) ℤ),
    χ.IsQuadratic ∧ χ ≠ 1 ∧ SquarefreeQuotientPrimitive hm hs χ ∧
    E.natDegree ≤ 2*n+2*(d/100) ∧
    ∃ (a : K[X]) (w : ℕ) (z : ℝ), |z| ≤ 1 ∧ w ≤ t-b ∧ t-b ≤ w+t/100 ∧
      x = z * (quadraticShortCharacterSum K E χ a w : ℝ)

theorem primitive_box_width (p n d t w m : ℕ) (hp : 3 ≤ p)
    (hd : 200 ≤ d) (hn : n < 200*d) (ht : t = fiberDim p (d-d/100))
    (hw : t ≤ w+2*(t/100)) (hm : m ≤ 2*n+2*(d/100)) :
    0 < w ∧ m ≤ 413*p*w ∧ n ≤ 207*p*w := by
  obtain ⟨ht',_,hpt,_⟩ := fiberDim_bounds p (d-d/100) hp (by omega)
  rw [← ht] at ht' hpt
  have h := Nat.mul_le_mul_left p (show 98*t ≤ 100*w by omega)
  rw [show p*(98*t) = 98*(p*t) by ring, show p*(100*w) = 100*(p*w) by ring] at h
  rw [Nat.mul_assoc,Nat.mul_assoc 207]
  omega

theorem primitive_scale (p : ℕ) (hp : 3 ≤ p) (hf : FieldSizeHypothesis K p) :
    Real.exp 1 / (1/(600*(p : ℝ))) ≤
      (fieldSize K)^((1 : ℝ)/2-longEps (fieldSize K) p) := by
  have hq := lt_trans zero_lt_one (fieldSize_gt_one K)
  have hs := Real.sqrt_pos.mpr hq
  change _ ≤ qpow _ _
  rw [sub_eq_add_neg, qpow_add _ _ _ hq, long_decay_identity _ _ hp hf.2.2]
  rw [show qpow (fieldSize K) (1/2) = Real.sqrt (fieldSize K) by
    exact (Real.sqrt_eq_rpow _).symm]
  field_simp
  exact le_rfl

theorem primitive_box_bound (p : ℕ) (hp : 3 ≤ p) (hf : FieldSizeHypothesis K p)
    {A : ℝ} (hA : 1 ≤ A) (H : PrimitiveQuadraticShortBound K A)
    (E : K[X]) (hm : E.Monic) (hs : Squarefree E)
    (χ : MulChar (K[X] ⧸ Ideal.span {E}) ℤ) (hc : χ.IsQuadratic) (hn : χ ≠ 1)
    (hprim : SquarefreeQuotientPrimitive hm hs χ) (a : K[X]) (w : ℕ) (hw : 0 < w)
    (hdeg : E.natDegree ≤ 413*p*w) :
    ‖quadraticShortCharacterSum K E χ a w‖ ≤
      A*qpow (fieldSize K) ((1-longEps (fieldSize K) p)*w) := by
  have hA0 : 0 ≤ A := by linarith
  rcases le_or_gt E.natDegree w with he|he
  · rw [quadraticShortCharacterSum_eq_zero_of_natDegree_le E hm χ hn a w he,norm_zero]
    exact mul_nonneg hA0 (qpow_nonneg _ _ (by linarith [fieldSize_gt_one K]))
  have h := H E hm hs χ hc hn hprim a w he.le
  rw [Nat.card_eq_fintype_card,mul_assoc] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ hA0
  apply binomial_character_bound (fieldSize_gt_one K) (by positivity) _ _ hw _
    (primitive_scale K p hp hf)
  rw [one_div,inv_mul_le_iff₀ (by positivity)]
  exact_mod_cast (show E.natDegree ≤ 600*p*w by
    rw [Nat.mul_assoc] at hdeg ⊢
    omega)

#print axioms primitive_box_width
#print axioms primitive_scale
#print axioms primitive_box_bound
end
end TwinGoldFqt

/-! Distinct surviving affine signs give a primitive piece by CRT. -/
namespace TwinGoldFqt
noncomputable section
open ChowlaAndTwinPrimeOverFqT Polynomial
open scoped Classical
variable (K : Type*) [Field K] [Fintype K]

theorem prime_shift_CRT (S : Finset K[X]) (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    (r : K[X] → K[X]) : ∃ a : K[X], ∀ P ∈ S, P ∣ a-r P := by
  let v := fun P : S => AdjoinRoot.mk (P : K[X]) (r P)
  obtain ⟨y,hy⟩ := (completeCRT K S hS).surjective v
  obtain ⟨a,rfl⟩ := AdjoinRoot.mk_surjective y
  refine ⟨a, fun P hP => ?_⟩
  rw [← residue_eq_zero_iff K,map_sub,sub_eq_zero]
  exact congrFun hy ⟨P,hP⟩

theorem jacobi_modulus_product (S : Finset K[X]) (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    (f : K[X]) :
    ChowlaAndTwinPrimeOverFqT.jacobiSymbol (completeModulus K S) f =
      ∏ P ∈ S, ChowlaAndTwinPrimeOverFqT.jacobiSymbol P f := by
  induction S using Finset.induction_on with
  | empty => simp [completeModulus]
  | @insert P S hP ih =>
    have hs : ∀ Q ∈ S, Q.Monic ∧ Irreducible Q :=
      fun Q hQ => hS Q (Finset.mem_insert_of_mem hQ)
    unfold completeModulus at *
    rw [Finset.prod_insert hP,Finset.prod_insert hP,
      jacobiSymbol_mul_left (hS P (Finset.mem_insert_self _ _)).1
        (show (∏ Q ∈ S, Q).Monic from completeModulus_monic K S hs),ih hs]

theorem jacobi_modulus_nonprincipal (hodd : ringChar K ≠ 2)
    (S : Finset K[X]) (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P) (hne : S.Nonempty) :
    quotientJacobi (completeModulus_monic K S hS) ≠ 1 := by
  obtain ⟨P,hP⟩ := hne
  obtain ⟨g,hg⟩ := jacobiSymbol_exists_neg_one_of_irreducible hodd (hS P hP).1 (hS P hP).2
  obtain ⟨a,ha⟩ := prime_shift_CRT K S hS (fun Q => if Q=P then g else 1)
  have hv : ChowlaAndTwinPrimeOverFqT.jacobiSymbol (completeModulus K S) a = -1 := by
    rw [jacobi_modulus_product K S hS,Finset.prod_eq_single_of_mem P hP]
    · simpa [hg] using jacobiSymbol_eq_of_dvd_sub (hS P hP).1 (ha P hP)
    · intro Q hQ hne
      simpa [hne] using jacobiSymbol_eq_of_dvd_sub (hS Q hQ).1 (ha Q hQ)
  let x := Ideal.Quotient.mk (Ideal.span {completeModulus K S}) a
  have he : quotientJacobi (completeModulus_monic K S hS) x = -1 := hv
  have hu : IsUnit x := by
    by_contra hn
    have hz := (quotientJacobi_eq_zero_iff (completeModulus_monic K S hS) x).mpr hn
    omega
  intro h
  rw [h,MulChar.one_apply hu] at he
  norm_num at he

theorem signed_affine_CRT (p : ℕ) [CharP K p] (hp : p.Prime) (ho : p ≠ 2)
    (S : Finset K[X]) (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    (u v : K[X] → K[X]) (hu : ∀ P ∈ S, IsCoprime (u P) P) :
    ∃ (a : K[X]) (z : ℤ), z^2 = 1 ∧ ∀ J : K[X],
      (∏ P ∈ S, normLocalCharacter K P (v P + u P*J)) =
        z * quotientJacobi (completeModulus_monic K S hS)
          (Ideal.Quotient.mk (Ideal.span {completeModulus K S}) (a+J)) := by
  have hex : ∀ P ∈ S, ∃ r : K[X], P ∣ v P - u P*r := by
    intro P hP
    obtain ⟨x,y,h⟩ := hu P hP
    refine ⟨x*v P,y*v P,?_⟩
    linear_combination -v P*h
  choose! r hr using hex
  obtain ⟨a,ha⟩ := prime_shift_CRT K S hS r
  refine ⟨a, ∏ P ∈ S, ChowlaAndTwinPrimeOverFqT.jacobiSymbol P (u P), ?_, ?_⟩
  · rw [← Finset.prod_pow]
    exact Finset.prod_eq_one fun P hP => jacobiSymbol_sq_eq_one (hu P hP).symm
  intro J
  rw [quotientJacobi_mk,jacobi_modulus_product K S hS,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro P hP
  obtain ⟨hm,hi⟩ := hS P hP
  rw [normLocalCharacter_eq K P _ hm hi p hp ho,residueNorm,
    AdjoinRoot.norm_mk_eq_resultant hm,← jacobiSymbol_mul hm]
  apply jacobiSymbol_eq_of_dvd_sub hm
  convert dvd_sub (hr P hP) (dvd_mul_of_dvd_right (ha P hP) (u P)) using 1
  ring

#print axioms prime_shift_CRT
#print axioms jacobi_modulus_product
#print axioms jacobi_modulus_nonprincipal
#print axioms signed_affine_CRT
end
end TwinGoldFqt

namespace TwinGoldFqt
noncomputable section
open ChowlaAndTwinPrimeOverFqT Polynomial
open scoped Classical
variable (K : Type*) [Field K] [Fintype K]

theorem character_sum_residues (E : K[X]) (χ : MulChar (K[X] ⧸ Ideal.span {E}) ℤ)
    (a : K[X]) (w : ℕ) :
    quadraticShortCharacterSum K E χ a w =
      ∑ J ∈ residues K w, χ (Ideal.Quotient.mk (Ideal.span {E}) (a+J)) := by
  let _ : Fintype (degreeLT K w) := Fintype.ofEquiv _ (degreeLTEquiv K w).symm.toEquiv
  rw [quadraticShortCharacterSum,tsum_fintype]
  refine Finset.sum_bij (fun J _ => J.val) ?_ ?_ ?_ (fun _ _ => rfl)
  · exact fun J _ => (residue_degree_iff K w J).mpr (mem_degreeLT.mp J.property)
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro J hJ
    exact ⟨⟨J,mem_degreeLT.mpr ((residue_degree_iff K w J).mp hJ)⟩,Finset.mem_univ _,rfl⟩

/-- One translated local quadratic sign at each remaining prime.
The domain is the companion's own residue box, with any scalar of norm at most one. -/
theorem primitive_piece_of_local_signs (p : ℕ) [CharP K p] (hp : p.Prime) (ho : p ≠ 2)
    (n d t b w : ℕ) (hw : w ≤ t-b) (hw' : t-b ≤ w+t/100)
    (S : Finset K[X]) (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P) (hne : S.Nonempty)
    (hdeg : (completeModulus K S).natDegree ≤ 2*n+2*(d/100))
    (u v : K[X] → K[X]) (hu : ∀ P ∈ S, IsCoprime (u P) P) (c : ℝ) (hc : |c| ≤ 1) :
    PrimitivePiece K n d t b
      (c * (↑(∑ J ∈ residues K w, ∏ P ∈ S, normLocalCharacter K P (v P + u P*J)) : ℝ)) := by
  obtain ⟨a,z,hz,h⟩ := signed_affine_CRT K p hp ho S hS u v hu
  have hm := completeModulus_monic K S hS
  have hs : Squarefree (completeModulus K S) := squarefree_monic_prime_product K S
    (fun P hP => ⟨(hS P hP).1,(hS P hP).2.prime⟩)
  have hodd : ringChar K ≠ 2 := by
    rwa [CharP.ringChar_of_prime_eq_zero hp (CharP.cast_eq_zero K p)]
  refine Or.inr ⟨_,hm,hs,quotientJacobi hm,quotientJacobi_isQuadratic hm,
    jacobi_modulus_nonprincipal K hodd S hS hne,
    quotientJacobi_squarefree_primitive hodd hm hs,hdeg,a,w,c*z,?_,hw,hw',?_⟩
  · have hz' : (z : ℝ)^2 = 1 := by exact_mod_cast hz
    rw [abs_mul,show |(z : ℝ)| = 1 by nlinarith [sq_abs (z : ℝ),abs_nonneg (z : ℝ)],mul_one]
    exact hc
  · rw [Finset.sum_congr rfl (fun J _ => h J),← Finset.mul_sum,Int.cast_mul,
      character_sum_residues,mul_assoc]

#print axioms character_sum_residues
#print axioms primitive_piece_of_local_signs
end
end TwinGoldFqt

namespace TwinGoldFqt
noncomputable section
open ChowlaAndTwinPrimeOverFqT Polynomial
open scoped Classical
variable (K : Type*) [Field K] [Fintype K]

theorem primitive_piece_saving (p : ℕ) (hp : 3 ≤ p) (hf : FieldSizeHypothesis K p)
    {A : ℝ} (hA : 1 ≤ A) (H : PrimitiveQuadraticShortBound K A)
    (e : ℝ) (he : 0 < e) (hs : e ≤ splitLoss p)
    (he' : e ≤ longEps (fieldSize K) p / (414*p))
    (n d t b : ℕ) (hd : 200 ≤ d) (hn : n < 200*d)
    (ht : t = fiberDim p (d-d/100)) (hb : b ≤ t/100)
    (x : ℝ) (hx : PrimitivePiece K n d t b x) :
    |x| ≤ A*qpow (fieldSize K) (1+(t : ℝ)-b-2*e*n) := by
  have hq := (fieldSize_gt_one K).le
  have hq0 := zero_le_one.trans hq
  rcases hx with hx|⟨E,hm,hfE,χ,hc,hne,hprim,hdeg,a,w,z,hz,hw,hw',rfl⟩
  · have h := (split_numerics p n d (d-d/100) hp hd hn rfl).2.1
    rw [← ht] at h
    refine hx.trans (le_trans ?_ (le_mul_of_one_le_left (qpow_nonneg _ _ hq0) hA))
    rw [← qpow_nat]
    apply qpow_mono _ hq
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
    linarith [mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) n)]
  obtain ⟨hw0,hmw,hnw⟩ := primitive_box_width p n d t w E.natDegree hp hd hn ht (by omega) hdeg
  rw [abs_mul,← Real.norm_eq_abs (↑(quadraticShortCharacterSum K E χ a w) : ℝ),
    Int.norm_cast_real]
  apply (mul_le_of_le_one_left (norm_nonneg _) hz).trans
  apply (primitive_box_bound K p hp hf hA H E hm hfE χ hc hne hprim a w hw0 hmw).trans
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hA)
  apply qpow_mono _ hq
  have hwt : (w : ℝ)+b ≤ t := by exact_mod_cast (show w+b ≤ t by omega)
  have hn' : (n : ℝ) ≤ 207*p*w := by exact_mod_cast hnw
  have h₁ := mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mp he')
    (Nat.cast_nonneg (α := ℝ) w)
  linarith only [hwt,h₁,mul_le_mul_of_nonneg_left hn' he.le]

theorem primitive_expansion_saving (p : ℕ) [CharP K p] (hp : 3 ≤ p) (hf : FieldSizeHypothesis K p)
    {A : ℝ} (hA : 1 ≤ A) (H : PrimitiveQuadraticShortBound K A) :
    ∃ e C : ℝ, 0 < e ∧ 0 ≤ C ∧ ∀ n d t : ℕ, 200 ≤ d → n < 200*d →
      t = fiberDim p (d-d/100) → ∀ x, PrimitiveExpansion K n d t x →
        |x| ≤ C*qpow (fieldSize K) ((t : ℝ)-e*n) := by
  let q := fieldSize K
  have hq : 2 ≤ q := by
    have h := reciprocal_threshold K p hf
    rw [Nat.card_eq_fintype_card] at h
    exact le_trans (by norm_num : (2:ℝ) ≤ 128) h
  have hq0 : 0 < q := by linarith
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  let e := min (splitLoss p) (longEps q p / (414*p))
  have he : 0 < e := lt_min (by unfold splitLoss; positivity)
    (div_pos (long_threshold q p hp hf.2.2).2.1 (by positivity))
  obtain ⟨L,hL,hfac⟩ := two_pow_prime_count_uniform K (e/6) (by positivity) hq
  refine ⟨e,L^3*A*q,he,by positivity,?_⟩
  rintro n d t hd hn ht x ⟨F,M,b,f,hF,hdeg,hb,hM,rfl,hf'⟩
  have hcard : (M : ℝ) ≤ q^b*((2 : ℝ)^(primeDivisors K F).card)^3 := by
    unfold q fieldSize
    exact_mod_cast hM
  let r := e/6*(↑(2*n : ℕ) : ℝ)
  have hfac' : (2:ℝ)^(primeDivisors K F).card ≤ L*qpow q r :=
    hfac (2*n) F hF (by omega)
  have hc := hcard.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hfac' 3) (pow_nonneg hq0.le _))
  have hpiece (i : Fin M) : PrimitivePiece K n d t b (f i) := by
    rcases hf' i with h|⟨S,u,v,w,c,hS,hne,hm,hu,hc,hw,hw',hx⟩
    · exact Or.inl h
    rw [hx]
    exact primitive_piece_of_local_signs K p hf.1 (by omega) n d t b w hw hw'
      S hS hne hm u v hu c hc
  have hbnd := sum_bound_card Finset.univ f _
    (fun i _ => primitive_piece_saving K p hp hf hA H e he (min_le_left _ _) (min_le_right _ _)
      n d t b hd hn ht hb _ (hpiece i))
  rw [Finset.card_univ,Fintype.card_fin] at hbnd
  apply hbnd.trans
  apply (mul_le_mul_of_nonneg_right hc (mul_nonneg hA0 (qpow_nonneg _ _ hq0.le))).trans
  have hpow : (qpow q r)^3 = qpow q (r+r+r) := by
    rw [qpow_add _ _ _ hq0,qpow_add _ _ _ hq0]; ring
  rw [mul_pow,hpow,← qpow_nat]
  have hid : qpow q (b : ℝ)*qpow q (r+r+r)*qpow q (1+(t : ℝ)-b-2*e*n) =
      q*qpow q ((t : ℝ)-e*n) := by
    rw [← qpow_add _ _ _ hq0,← qpow_add _ _ _ hq0,
      show (b : ℝ)+(r+r+r)+(1+t-b-2*e*n) = 1+(t-e*n) by unfold r; push_cast; ring,
      qpow_add _ _ _ hq0,show qpow q 1 = q by exact Real.rpow_one _]
  change qpow q b * (L^3*qpow q (r+r+r)) * (A*qpow q (1+(t : ℝ)-b-2*e*n)) ≤
    L^3*A*q*qpow q ((t : ℝ)-e*n)
  exact le_of_eq (by linear_combination L^3*A*hid)

#print axioms primitive_piece_saving
#print axioms primitive_expansion_saving
end
end TwinGoldFqt

namespace TwinGoldFqt
noncomputable section
open ChowlaAndTwinPrimeOverFqT
open scoped Classical
variable (K : Type*) [Field K] [Fintype K]

theorem averaged_of_primitive_expansion (p : ℕ) [CharP K p] (hf : FieldSizeHypothesis K p)
    {A : ℝ} (hA : 1 ≤ A) (H : PrimitiveQuadraticShortBound K A)
    (hexp : SplitExpansionInput K p) : AveragedRegularInput K p := by
  have hp : 3 ≤ p := by
    have := hf.1.two_le
    obtain ⟨k,hk⟩ := hf.2.1
    omega
  obtain ⟨e,C,he,hC,h⟩ := primitive_expansion_saving K p hp hf hA H
  refine ⟨e,C,he,hC,?_⟩
  intro n j l hj T B Q hs d u v hd R hR hi hcop a ha hv D t Y hY hr
  have hn := (signed_pair_data K n j l T B Q (odd_field_two_ne_zero K p hp) hj hs).1
  have hdeg := ((mem_monics_iff K _ R).mp hR).2
  exact h n d t hd hn (by unfold t D; rw [hdeg]) _
    (hexp n j l hj T B Q hs hd R hR hi hcop a ha hv Y hY hr)

theorem twin_and_goldbach_of_primitive_expansion (p : ℕ) [CharP K p]
    (hf : FieldSizeHypothesis K p) {A : ℝ} (hA : 1 ≤ A)
    (H : PrimitiveQuadraticShortBound K A) (hexp : SplitExpansionInput K p) :
    TheoremOne K ∧ (∃ c : ℝ, 0 < c ∧ PrimePairAsymptotic K c) ∧
      (∃ c : ℝ, 0 < c ∧ GoldbachAsymptotic K c) :=
  twin_and_goldbach_of_averaged K p hf (external_progression_of_primitive K p hf hA H)
    (averaged_of_primitive_expansion K p hf hA H hexp)

theorem twin_and_goldbach_of_betti_expansion (p : ℕ) [CharP K p]
    (hf : FieldSizeHypothesis K p) (H : IntervalBettiInput K)
    (hexp : SplitExpansionInput K p) :
    TheoremOne K ∧ (∃ c : ℝ, 0 < c ∧ PrimePairAsymptotic K c) ∧
      (∃ c : ℝ, 0 < c ∧ GoldbachAsymptotic K c) := by
  have hodd : ringChar K ≠ 2 := by
    rw [CharP.ringChar_of_prime_eq_zero hf.1 (CharP.cast_eq_zero K p)]
    obtain ⟨k,hk⟩ := hf.2.1
    omega
  exact twin_and_goldbach_of_primitive_expansion K p hf
    (by linarith [Real.sqrt_nonneg (Nat.card K)]) (primitive_of_interval_betti K hodd H) hexp

#print axioms averaged_of_primitive_expansion
#print axioms twin_and_goldbach_of_primitive_expansion
#print axioms twin_and_goldbach_of_betti_expansion
end
end TwinGoldFqt

namespace TwinGoldFqt
open ChowlaAndTwinPrimeOverFqT
variable (K : Type*) [Field K] [Fintype K] (p : ℕ) [CharP K p]

theorem twin_and_goldbach_of_primitive (hf : FieldSizeHypothesis K p)
    {A : ℝ} (hA : 1 ≤ A) (H : PrimitiveQuadraticShortBound K A) :
    TheoremOne K ∧ (∃ c : ℝ, 0 < c ∧ PrimePairAsymptotic K c) ∧
      (∃ c : ℝ, 0 < c ∧ GoldbachAsymptotic K c) := by
  have ho : p ≠ 2 := by obtain ⟨k,hk⟩ := hf.2.1; omega
  exact twin_and_goldbach_of_primitive_expansion K p hf hA H
    (split_expansion_proved K p hf.1 ho)

theorem twin_and_goldbach_of_interval_betti (hf : FieldSizeHypothesis K p)
    (H : IntervalBettiInput K) :
    TheoremOne K ∧ (∃ c : ℝ, 0 < c ∧ PrimePairAsymptotic K c) ∧
      (∃ c : ℝ, 0 < c ∧ GoldbachAsymptotic K c) := by
  have ho : p ≠ 2 := by obtain ⟨k,hk⟩ := hf.2.1; omega
  exact twin_and_goldbach_of_betti_expansion K p hf H (split_expansion_proved K p hf.1 ho)

#print axioms twin_and_goldbach_of_primitive
#print axioms twin_and_goldbach_of_interval_betti
end TwinGoldFqt

/-! Normalize an interval modulo E and modulo its box. In odd modulus
degree, the zero coset has exact cancellation by nonsquare dilation. -/
namespace TwinGoldFqt
noncomputable section
open Polynomial
open scoped Classical
variable (K : Type*) [Field K] [Fintype K]
open ChowlaAndTwinPrimeOverFqT

def intervalValue (E a : K[X]) (t : ℕ) : ℤ :=
  ∑ v : Fin t → K, quadraticChar K (MvPolynomial.eval v (intervalNormPoly E a t))

theorem interval_jacobi (hodd : ringChar K ≠ 2) (E a : K[X]) (t : ℕ)
    (hm : E.Monic) (hs : Squarefree E) :
    intervalValue K E a t =
      ∑ Z ∈ residues K t, ChowlaAndTwinPrimeOverFqT.jacobiSymbol E (a+Z) := by
  unfold intervalValue
  rw [← primitive_norm_box K hodd E hm hs (quotientJacobi hm)
    (quotientJacobi_isQuadratic hm) (quotientJacobi_squarefree_primitive hodd hm hs),
    character_sum_residues]
  simp only [quotientJacobi_mk]

theorem interval_reduce (hodd : ringChar K ≠ 2) (E a : K[X]) (t : ℕ)
    (hm : E.Monic) (hs : Squarefree E) (ht : t ≤ E.natDegree) :
    ∃ b ∈ residues K E.natDegree, X^t ∣ b ∧ intervalValue K E a t = intervalValue K E b t := by
  let u := a %ₘ E
  let v := u %ₘ (X^t)
  have hv : v ∈ residues K t := by
    simpa only [natDegree_X_pow] using residue_remainder_mem K (X^t) u (monic_X_pow _)
  refine ⟨u-v,residues_sub K _ _ _ (residue_remainder_mem K E a hm)
    (residue_inclusion K _ _ v ht hv),remainder_congr K _ _ (monic_X_pow _),?_⟩
  rw [interval_jacobi K hodd E a t hm hs,interval_jacobi K hodd E (u-v) t hm hs]
  apply Finset.sum_bij (fun Z _ => v+Z)
  · exact fun Z hZ => residues_add K _ _ _ hv hZ
  · exact fun _ _ _ _ h => add_left_cancel h
  · intro Y hY
    exact ⟨Y-v,residues_sub K _ _ _ hY hv,by ring⟩
  · intro Z _
    apply jacobiSymbol_eq_of_dvd_sub hm
    rw [show a+Z-(u-v+(v+Z)) = a-u by ring]
    exact remainder_congr K E a hm

theorem interval_zero_odd (hodd : ringChar K ≠ 2) (E : K[X]) (t : ℕ)
    (hm : E.Monic) (hs : Squarefree E) (ho : Odd E.natDegree) :
    intervalValue K E 0 t = 0 := by
  obtain ⟨c,hc⟩ := quadraticChar_exists_neg_one hodd
  have hc0 : c ≠ 0 := by intro h; rw [h,quadraticChar_zero] at hc; norm_num at hc
  have hmul (z : K) (Z : K[X]) (hZ : Z ∈ residues K t) : C z*Z ∈ residues K t := by
    rw [mem_residues_iff]
    intro k hk
    rw [coeff_C_mul,(mem_residues_iff K _ _).mp hZ _ hk,mul_zero]
  have hchar : ChowlaAndTwinPrimeOverFqT.jacobiSymbol E (C c) = -1 := by
    rw [ChowlaAndTwinPrimeOverFqT.jacobiSymbol,resultant_C_right,natDegree_C,pow_zero,
      one_mul,map_pow,hc,ho.neg_one_pow]
  rw [interval_jacobi K hodd E 0 t hm hs]
  simp only [zero_add]
  let J := ChowlaAndTwinPrimeOverFqT.jacobiSymbol E
  have hsum : ∑ Z ∈ residues K t, -J Z = ∑ Z ∈ residues K t, J Z := by
    apply Finset.sum_bij (fun Z _ => C c*Z)
    · exact fun _ h => hmul _ _ h
    · exact fun _ _ _ _ h => mul_left_cancel₀ (C_ne_zero.mpr hc0) h
    · intro Y hY
      exact ⟨_,hmul c⁻¹ Y hY,by rw [← mul_assoc,← map_mul,mul_inv_cancel₀ hc0,map_one,one_mul]⟩
    · intro Z _
      unfold J
      rw [jacobiSymbol_mul hm,hchar,neg_one_mul]
  rw [Finset.sum_neg_distrib] at hsum
  change ∑ Z ∈ residues K t, J Z = 0
  omega

def ReducedIntervalBettiInput : Prop :=
  ∀ E : K[X], E.Monic → Squarefree E → ∀ a ∈ residues K E.natDegree, ∀ t : ℕ,
  X^t ∣ a → (a = 0 → ¬ Odd E.natDegree) →
  t < E.natDegree → intervalEnvelope K E.natDegree t < (Nat.card K : ℝ)^t →
  ∃ β : ℤ → ℕ,
    (∀ i, β i ≤ if i = t then 2 * (E.natDegree-1).choose t
      else if i = (t : ℤ)+1 then 2 * (E.natDegree-1).choose t else 0) ∧
    ‖(intervalValue K E a t : ℝ)‖ ≤
      ∑ᶠ i : ℤ, (β i : ℝ) * (Fintype.card K : ℝ)^((i : ℝ)/2)

theorem interval_betti_of_reduced (hodd : ringChar K ≠ 2)
    (H : ReducedIntervalBettiInput K) : IntervalBettiInput K := by
  intro E hm hs a t ht hl
  obtain ⟨b,hb,hdiv,he⟩ := interval_reduce K hodd E a t hm hs ht.le
  unfold intervalValue at he
  rw [he]
  by_cases hz : b = 0 ∧ Odd E.natDegree
  · obtain ⟨rfl,ho⟩ := hz
    have h := interval_zero_odd K hodd E t hm hs ho
    unfold intervalValue at h
    exact ⟨fun _ => 0,fun i => Nat.zero_le _,by rw [h]; simp⟩
  exact H E hm hs b hb t hdiv (fun h ho => hz ⟨h,ho⟩) ht hl

theorem twin_and_goldbach_of_reduced_betti (p : ℕ) [CharP K p] (hf : FieldSizeHypothesis K p)
    (H : ReducedIntervalBettiInput K) :
    TheoremOne K ∧ (∃ c : ℝ, 0 < c ∧ PrimePairAsymptotic K c) ∧
      (∃ c : ℝ, 0 < c ∧ GoldbachAsymptotic K c) := by
  have hodd : ringChar K ≠ 2 := by
    rw [CharP.ringChar_of_prime_eq_zero hf.1 (CharP.cast_eq_zero K p)]
    obtain ⟨k,hk⟩ := hf.2.1
    omega
  exact twin_and_goldbach_of_interval_betti K p hf (interval_betti_of_reduced K hodd H)

#print axioms interval_jacobi
#print axioms interval_reduce
#print axioms interval_zero_odd
#print axioms interval_betti_of_reduced
#print axioms twin_and_goldbach_of_reduced_betti
end
end TwinGoldFqt
