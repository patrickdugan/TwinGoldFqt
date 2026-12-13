import TwinGoldFqt.EulerDecay

/-! Exact boxes of normalized prime multiplicities. These supply
finite signed Euler products, in addition to the absolute majorant.
The monic restriction makes factor multiplicities injective. -/
namespace TwinGoldFqt
open UniqueFactorizationMonoid
noncomputable section
attribute [local instance] Classical.propDecidable
variable (K : Type*) [Field K] [Fintype K]

theorem power_product_multiplicity (T : Finset (Polynomial K))
    (hT : ∀ P ∈ T, P.Monic ∧ Irreducible P) (a : Polynomial K → ℕ)
    (R : Polynomial K) :
    factorMultiplicity K (∏ P ∈ T,P^a P) R =
      if R ∈ T then a R else 0 := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    simp [factorMultiplicity,normalizedFactors_one]
  | @insert P T hp ih =>
    have hp' := hT P (Finset.mem_insert_self _ _)
    have ht : ∀ P ∈ T, P.Monic ∧ Irreducible P :=
      fun P hP => hT P (Finset.mem_insert_of_mem hP)
    have hm := Polynomial.monic_prod_of_monic T (fun P => P^a P)
      (fun P hP => (ht P hP).1.pow _)
    have hrec := ih ht
    rw [Finset.prod_insert hp]
    unfold factorMultiplicity at *
    rw [normalizedFactors_mul (pow_ne_zero _ hp'.1.ne_zero) hm.ne_zero,
      hp'.2.normalizedFactors_pow,hp'.1.normalize_eq_self,Multiset.count_add,hrec]
    by_cases hr : R=P
    · subst R
      simp [hp]
    · simp [hr,Ne.symm hr,Multiset.mem_replicate]

theorem power_product_support (T : Finset (Polynomial K))
    (hT : ∀ P ∈ T, P.Monic ∧ Irreducible P) (a : Polynomial K → ℕ) :
    primeDivisors K (∏ P ∈ T,P^a P) ⊆ T := by
  classical
  let f := ∏ P ∈ T,P^a P
  have hm : f.Monic := Polynomial.monic_prod_of_monic T (fun P => P^a P)
    (fun P hP => (hT P hP).1.pow _)
  intro R hr
  obtain ⟨hm',hi,hd⟩ := primeDivisor_properties K f R hr
  have hpos := (multiplicity_positive_iff K f R hm.ne_zero hm' hi).mpr hd
  by_contra hn
  have he := power_product_multiplicity K T hT a R
  rw [if_neg hn] at he
  change factorMultiplicity K f R = 0 at he
  omega

abbrev MonicPolynomial := {f : Polynomial K // f.Monic}

def boxExponent (T : Finset (Polynomial K)) (N : ℕ)
    (a : ↥T → Fin (N+1)) (P : Polynomial K) : ℕ :=
  if h : P ∈ T then (a ⟨P,h⟩).val else 0

def boxPolynomial (T : Finset (Polynomial K))
    (hT : ∀ P ∈ T, P.Monic ∧ Irreducible P) (N : ℕ)
    (a : ↥T → Fin (N+1)) : MonicPolynomial K :=
  ⟨∏ P ∈ T,P^boxExponent K T N a P,
    Polynomial.monic_prod_of_monic T _ (fun P hP => (hT P hP).1.pow _)⟩

theorem boxPolynomial_injective (T : Finset (Polynomial K))
    (hT : ∀ P ∈ T, P.Monic ∧ Irreducible P) (N : ℕ) :
    Function.Injective (boxPolynomial K T hT N) := by
  classical
  intro a b he
  funext P
  have h := congrArg (fun f : MonicPolynomial K => factorMultiplicity K f.val P.val) he
  change factorMultiplicity K (∏ R ∈ T,R^boxExponent K T N a R) P.val =
    factorMultiplicity K (∏ R ∈ T,R^boxExponent K T N b R) P.val at h
  rw [power_product_multiplicity K T hT, power_product_multiplicity K T hT,
    if_pos P.property,if_pos P.property] at h
  unfold boxExponent at h
  rw [dif_pos P.property,dif_pos P.property] at h
  exact Fin.ext h

def monicBox (T : Finset (Polynomial K))
    (hT : ∀ P ∈ T, P.Monic ∧ Irreducible P) (N : ℕ) :
    Finset (MonicPolynomial K) := by
  classical
  exact Finset.univ.image (boxPolynomial K T hT N)

theorem mem_monicBox_of_support (T : Finset (Polynomial K))
    (hT : ∀ P ∈ T, P.Monic ∧ Irreducible P) (N : ℕ)
    (f : MonicPolynomial K) (hs : primeDivisors K f.val ⊆ T)
    (hd : f.val.natDegree ≤ N) : f ∈ monicBox K T hT N := by
  classical
  let a : ↥T → Fin (N+1) := fun P =>
    ⟨factorMultiplicity K f.val P.val,Nat.lt_succ_of_le
      ((multiplicity_le_degree K f.val P.val f.property).trans hd)⟩
  unfold monicBox
  apply Finset.mem_image.mpr
  refine ⟨a,Finset.mem_univ _,?_⟩
  apply Subtype.ext
  change (∏ P ∈ T,P^boxExponent K T N a P)=f.val
  calc
    _ = ∏ P ∈ T,P^factorMultiplicity K f.val P := by
      apply Finset.prod_congr rfl
      intro P hP
      simp [boxExponent,hP,a]
    _ = _ := monic_power_box_product K f.val f.property T hs

def monicHWeight (h : Polynomial K) (t : ℝ) (f : MonicPolynomial K) : ℝ :=
  eulerHWeight K h f.val*t^f.val.natDegree

theorem monicBox_weight_sum (h : Polynomial K) (t : ℝ)
    (T : Finset (Polynomial K)) (hT : ∀ P ∈ T, P.Monic ∧ Irreducible P)
    (N : ℕ) :
    (monicBox K T hT N).sum (monicHWeight K h t) =
      ∏ P ∈ T, ∑ e ∈ Finset.range (N+1), hPowerWeight K h P t e := by
  classical
  unfold monicBox
  rw [Finset.sum_image (boxPolynomial_injective K T hT N).injOn]
  have hweight : ∀ a : ↥T → Fin (N+1),
      monicHWeight K h t (boxPolynomial K T hT N a) =
        ∏ P : ↥T, hPowerWeight K h P.val t (a P).val := by
    intro a
    let f := boxPolynomial K T hT N a
    have hs : primeDivisors K f.val ⊆ T :=
      power_product_support K T hT (boxExponent K T N a)
    have he := hWeight_box_product K h f.val f.property T hs
      (fun P hP => (hT P hP).1) t
    have hm : ∀ P ∈ T, factorMultiplicity K f.val P = boxExponent K T N a P := by
      intro P hp
      change factorMultiplicity K (∏ R ∈ T,R^boxExponent K T N a R) P = _
      rw [power_product_multiplicity K T hT,if_pos hp]
    unfold monicHWeight
    change eulerHWeight K h f.val*t^f.val.natDegree = _
    rw [he]
    have hh : (∏ P ∈ T,hPowerWeight K h P t (factorMultiplicity K f.val P)) =
        ∏ P ∈ T,hPowerWeight K h P t (boxExponent K T N a P) := by
      apply Finset.prod_congr rfl
      intro P hp
      rw [hm P hp]
    rw [hh,← Finset.prod_attach T]
    change (∏ P : ↥T, hPowerWeight K h P.val t (boxExponent K T N a P.val)) = _
    apply Finset.prod_congr rfl
    intro P _
    simp [boxExponent,P.property]
  simp_rw [hweight]
  calc
    _ = ∏ P : ↥T, ∑ e : Fin (N+1), hPowerWeight K h P.val t e.val :=
      (Fintype.prod_sum (fun (P : ↥T) (e : Fin (N+1)) =>
        hPowerWeight K h P.val t e.val)).symm
    _ = ∏ P : ↥T, ∑ e ∈ Finset.range (N+1), hPowerWeight K h P.val t e := by
      apply Finset.prod_congr rfl
      intro P _
      exact Fin.sum_univ_eq_sum_range (fun e : ℕ => hPowerWeight K h P.val t e) (N+1)
    _ = _ := by
      change (∏ P ∈ T.attach, ∑ e ∈ Finset.range (N+1), hPowerWeight K h P.val t e)=_
      exact Finset.prod_attach T (fun P : Polynomial K =>
        ∑ e ∈ Finset.range (N+1), hPowerWeight K h P t e)

theorem monicHWeight_abs_summable (h : Polynomial K) (hh : h ≠ 0)
    (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1/2) (hq : 2 ≤ fieldSize K) :
    Summable (fun f : MonicPolynomial K => |monicHWeight K h t f|) := by
  classical
  apply summable_of_sum_le (c :=
    (2:ℝ)^(primeDivisors K h).card*
      Real.exp (4*∑' P,monicDecay K (t/fieldSize K) P))
    (fun _ => abs_nonneg _)
  intro s
  let S := s.image (fun f : MonicPolynomial K => f.val)
  have hm : ∀ f ∈ S, f.Monic := by
    intro f hf
    obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hf
    exact g.property
  have he : (∑ f ∈ S, |eulerHWeight K h f*t^f.natDegree|) =
      ∑ f ∈ s, |monicHWeight K h t f| := by
    unfold S
    rw [Finset.sum_image Subtype.coe_injective.injOn]
    rfl
  rw [← he]
  exact hWeight_finite_uniform K h hh t ht ht' hq S hm

/-- The local geometric series at z=1 equals the actual singular
factor, with the exceptional P|h case included. -/
theorem hPowerWeight_sum_at_one (h P : Polynomial K)
    (hm : P.Monic) (hi : Irreducible P) (hq : 2 ≤ fieldSize K) :
    HasSum (hPowerWeight K h P (fieldSize K)⁻¹) (singularFactor K h P) := by
  classical
  let Q := primeNorm K P
  let v := Q⁻¹
  have hQ : 2 ≤ Q := hq.trans (primeNorm_ge_q K P hi)
  have hQ0 : 0 < Q := by linarith
  have hQ1 : 0 < Q-1 := by linarith
  have hv : 0 ≤ v := inv_nonneg.mpr hQ0.le
  have hv' : v < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have he : ((fieldSize K)⁻¹)^P.natDegree = v := by
    unfold v Q primeNorm
    rw [inv_pow]
  let w := hPowerWeight K h P (fieldSize K)⁻¹
  have hstep : ∀ e : ℕ, w (e+1)=((1+eulerStep K h P)*v)*v^e := by
    intro e
    unfold w
    rw [hPowerWeight_succ,he,pow_succ]
    ring
  have hs : Summable (fun e => w (e+1)) := by
    simp_rw [hstep]
    exact (summable_geometric_of_lt_one hv hv').mul_left _
  have hall : Summable w := (summable_nat_add_iff 1).mp hs
  have hsum := hall.sum_add_tsum_nat_add 1
  rw [Finset.sum_range_one,show w 0=1 from hPowerWeight_zero K h P _] at hsum
  have hh : (∑' e, w (e+1)) = ((1+eulerStep K h P)*v)*(1-v)⁻¹ := by
    simp_rw [hstep]
    rw [tsum_mul_left,tsum_geometric_of_lt_one hv hv']
  rw [hh] at hsum
  have hval : 1+((1+eulerStep K h P)*v)*(1-v)⁻¹ = singularFactor K h P := by
    unfold singularFactor eulerStep
    rw [if_pos (show P.Monic ∧ Irreducible P from ⟨hm,hi⟩)]
    change 1+((1+(if P ∣ h then 0 else -Q/(Q-1)))*Q⁻¹)*(1-Q⁻¹)⁻¹ =
      if P ∣ h then 1/(1-1/Q) else 1-1/(Q-1)^2
    have hqv : 1-Q⁻¹ ≠ 0 := by
      change 1-v ≠ 0
      linarith
    split_ifs <;> field_simp <;> ring
  rw [hval] at hsum
  exact hsum.symm ▸ hall.hasSum

#print axioms power_product_multiplicity
#print axioms power_product_support
#print axioms boxPolynomial_injective
#print axioms mem_monicBox_of_support
#print axioms monicBox_weight_sum
#print axioms monicHWeight_abs_summable
#print axioms hPowerWeight_sum_at_one
end
end TwinGoldFqt
