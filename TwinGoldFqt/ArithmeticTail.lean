import TwinGoldFqt.CompleteProduct

/-! Concrete arithmetic identities in Section 1 and the final
prime-pair conversion. All finite sets include only monic polynomials.
-/
namespace TwinGoldFqt
open UniqueFactorizationMonoid
noncomputable section

variable (K : Type*) [Field K] [Fintype K]

theorem fieldSize_gt_one : 1 < fieldSize K := by
  unfold fieldSize
  exact_mod_cast (Fintype.one_lt_card : 1 < Fintype.card K)

theorem monic_shift (n : ℕ) (f h : Polynomial K) (hf : f ∈ monics K n)
    (hh : h.natDegree < n) : f+h ∈ monics K n := by
  obtain ⟨hm,hd⟩ := (mem_monics_iff K n f).mp hf
  have hl : h.natDegree < f.natDegree := by omega
  exact (mem_monics_iff K n _).mpr
    ⟨hm.add_of_left (Polynomial.degree_lt_degree hl),
     (Polynomial.natDegree_add_eq_left_of_natDegree_lt hl).trans hd⟩

theorem monic_shift_back (n : ℕ) (f h : Polynomial K) (hf : f ∈ monics K n)
    (hh : h.natDegree < n) : f-h ∈ monics K n := by
  have hn : (-h).natDegree < n := by simpa using hh
  simpa only [sub_eq_add_neg] using monic_shift K n f (-h) hf hn

theorem monic_factor_mem (n : ℕ) (f C B : Polynomial K)
    (hf : f ∈ monics K n) (hc : C.Monic) (he : f = C*B) :
    B ∈ monics K (n-C.natDegree) := by
  obtain ⟨hm,hd⟩ := (mem_monics_iff K n f).mp hf
  rw [he] at hm hd
  have hb := hc.of_mul_monic_left hm
  rw [hc.natDegree_mul hb] at hd
  exact (mem_monics_iff K _ _).mpr ⟨hb,by omega⟩

theorem monic_mul_mem (j k : ℕ) (C B : Polynomial K)
    (hc : C ∈ monics K j) (hb : B ∈ monics K k) : C*B ∈ monics K (j+k) := by
  obtain ⟨hm,hj⟩ := (mem_monics_iff K j C).mp hc
  obtain ⟨hm',hk⟩ := (mem_monics_iff K k B).mp hb
  exact (mem_monics_iff K _ _).mpr ⟨hm.mul hm',by rw [hm.natDegree_mul hm',hj,hk]⟩

/-- Unique monic irreducible base of a positive prime power. -/
theorem prime_power_support (P : Polynomial K) (hm : P.Monic)
    (hi : Irreducible P) (e : ℕ) (he : 0 < e) :
    primeDivisors K (P^e) = {P} := by
  classical
  rw [← factorSupport_eq_primeDivisors K _ (pow_ne_zero e hi.ne_zero)]
  unfold factorSupport
  rw [hi.normalizedFactors_pow,hm.normalize_eq_self]
  ext R
  simp [Multiset.mem_replicate,he.ne',eq_comm]

theorem vonMangoldt_power (P : Polynomial K) (hm : P.Monic)
    (hi : Irreducible P) (e : ℕ) (he : 0 < e) :
    vonMangoldt K (P^e) = (P.natDegree : ℝ) := by
  classical
  unfold vonMangoldt
  rw [prime_power_support K P hm hi e he,Finset.sum_singleton]
  exact if_pos ⟨e,he,rfl⟩

theorem vonMangoldt_nonneg (f : Polynomial K) : 0 ≤ vonMangoldt K f := by
  classical
  unfold vonMangoldt
  apply Finset.sum_nonneg
  intro P _
  split_ifs <;> positivity

theorem vonMangoldt_le_degree (f : Polynomial K) (hf : f ≠ 0) :
    vonMangoldt K f ≤ (f.natDegree : ℝ) := by
  classical
  unfold vonMangoldt
  have hd := distinct_divisor_degree_bound K (primeDivisors K f) f hf
    (primeDivisor_properties K f)
  calc
    _ ≤ (primeDivisors K f).sum (fun P => (P.natDegree : ℝ)) := by
      apply Finset.sum_le_sum
      intro P _
      split_ifs
      · exact le_rfl
      · positivity
    _ ≤ _ := by exact_mod_cast hd

theorem vonMangoldt_nonzero_power (f : Polynomial K)
    (hf : vonMangoldt K f ≠ 0) :
    ∃ P : Polynomial K, P.Monic ∧ Irreducible P ∧ ∃ e : ℕ, 0 < e ∧ P^e=f := by
  classical
  by_contra h
  apply hf
  unfold vonMangoldt
  apply Finset.sum_eq_zero
  intro P hP
  have hp := primeDivisor_properties K f P hP
  apply if_neg
  intro he
  exact h ⟨P,hp.1,hp.2.1,he⟩

theorem coprime_of_common_weight (n : ℕ) (f h : Polynomial K)
    (hf : f ∈ monics K n) (hh : admissible K n h)
    (hw : vonMangoldt K f * vonMangoldt K (f+h) ≠ 0) :
    IsCoprime f h := by
  obtain ⟨P,hm,hi,e,he,hpe⟩ := vonMangoldt_nonzero_power K f (fun hz => hw (by simp [hz]))
  obtain ⟨R,hm',hi',k,hk,hrk⟩ := vonMangoldt_nonzero_power K (f+h) (fun hz => hw (by simp [hz]))
  by_contra hc
  have hp : ¬ IsCoprime P h := by
    intro hp
    apply hc
    rw [← hpe]
    exact hp.pow_left
  have hd : P ∣ h := (hi.isCoprime_or_dvd h).resolve_left hp
  have hpf : P ∣ f := by
    rw [← hpe]
    obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le he
    rw [ha,pow_add,pow_one]
    exact dvd_mul_right _ _
  have hpr : P ∣ R^k := by rw [hrk]; exact dvd_add hpf hd
  have hP' : P ∣ R := hi.prime.dvd_of_dvd_pow hpr
  have hPR := Polynomial.eq_of_monic_of_associated hm hm'
    ((hi.dvd_irreducible_iff_associated hi').mp hP')
  subst R
  have hn := ((mem_monics_iff K n f).mp hf).2
  have hn' := ((mem_monics_iff K n (f+h)).mp (monic_shift K n f h hf hh.2)).2
  rw [← hpe,hm.natDegree_pow] at hn
  rw [← hrk,hm.natDegree_pow] at hn'
  have hek : e = k := by
    apply Nat.eq_of_mul_eq_mul_right hi.natDegree_pos
    omega
  apply hh.1
  have hsum : f+h=f := by calc
    f+h = P^k := hrk.symm
    _ = P^e := by rw [hek]
    _ = f := hpe
  exact add_left_cancel (hsum.trans (add_zero f).symm)

/-- B -> h+CB is the exact reindexing of the progression, with no
asymptotic input. -/
theorem progression_reindex (n j : ℕ) (C h : Polynomial K)
    (hc : C ∈ monics K j) (hj : j ≤ n) (hh : h.natDegree < n) :
    (monics K (n-j)).sum (fun B => vonMangoldt K (h+C*B)) =
      progression K n C h := by
  classical
  obtain ⟨hm,hd⟩ := (mem_monics_iff K j C).mp hc
  unfold progression
  apply Finset.sum_bij (fun B _ => h+C*B)
  · intro B hB
    apply Finset.mem_filter.mpr
    have hprod := monic_mul_mem K j (n-j) C B hc hB
    rw [Nat.add_sub_of_le hj] at hprod
    refine ⟨by simpa only [add_comm] using monic_shift K n (C*B) h hprod hh,?_⟩
    exact ⟨B,by ring⟩
  · intro B _ B' _ he
    exact mul_left_cancel₀ hm.ne_zero (add_left_cancel he)
  · intro G hG
    obtain ⟨hGm,hGd⟩ := Finset.mem_filter.mp hG
    obtain ⟨B,hB⟩ := hGd
    have hmon := monic_shift_back K n G h hGm hh
    have hBm := monic_factor_mem K n (G-h) C B hmon hm hB
    rw [hd] at hBm
    exact ⟨B,hBm,by rw [← hB]; ring⟩
  · intros
    rfl

/-- Sign-weighted cardinalities and degrees of subsets. This is the
finite combinatorial derivative of the Euler product at z=1. -/
theorem alternating_subsets {ι : Type*} (s : Finset ι) :
    (∑ t ∈ s.powerset, (-1 : ℝ)^t.card) = if s.Nonempty then 0 else 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_powerset_insert ha]
    have he : ∀ t ∈ s.powerset, (-1 : ℝ)^(insert a t).card = -((-1 : ℝ)^t.card) := by
      intro t ht
      have hnt : a ∉ t := fun h => ha (Finset.mem_powerset.mp ht h)
      rw [Finset.card_insert_of_notMem hnt,pow_succ]
      ring
    rw [Finset.sum_congr rfl he,Finset.sum_neg_distrib]
    simp

theorem alternating_weighted_subsets {ι : Type*} (s : Finset ι) (w : ι → ℝ) :
    -(∑ t ∈ s.powerset, (-1 : ℝ)^t.card * t.sum w) =
      if s.card = 1 then s.sum w else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_powerset_insert ha]
    have he : ∀ t ∈ s.powerset, (-1 : ℝ)^(insert a t).card * (insert a t).sum w =
        -((-1 : ℝ)^t.card * t.sum w) - w a * (-1 : ℝ)^t.card := by
      intro t ht
      have hnt : a ∉ t := fun h => ha (Finset.mem_powerset.mp ht h)
      rw [Finset.card_insert_of_notMem hnt,Finset.sum_insert hnt,pow_succ]
      ring
    rw [Finset.sum_congr rfl he,Finset.sum_sub_distrib,Finset.sum_neg_distrib,
      ← Finset.mul_sum,alternating_subsets]
    by_cases hs : s.Nonempty
    · have hc : s.card ≠ 0 := Nat.ne_of_gt (Finset.card_pos.mpr hs)
      simp [hs,Finset.card_insert_of_notMem ha,hc]
    · have hs' := Finset.not_nonempty_iff_eq_empty.mp hs
      subst s
      simp

/-- The product of distinct monic primes has precisely those
normalized factors. This proves injectivity of the subset encoding. -/
theorem prime_product_support (s : Finset (Polynomial K))
    (hs : ∀ P ∈ s, P.Monic ∧ Irreducible P) :
    primeDivisors K (∏ P ∈ s,P) = s := by
  classical
  have hm := Polynomial.monic_prod_of_monic s (fun P => P) (fun P hP => (hs P hP).1)
  rw [← factorSupport_eq_primeDivisors K _ hm.ne_zero]
  unfold factorSupport
  have he : (∏ P ∈ s,P) = s.val.prod := by
    rw [Finset.prod_eq_multiset_prod]
    change (s.val.map id).prod = _
    rw [Multiset.map_id]
  have hmap : s.val.map normalize = s.val := by
    calc
      _ = s.val.map id := Multiset.map_congr rfl (fun P hP => (hs P hP).1.normalize_eq_self)
      _ = _ := Multiset.map_id _
  rw [he,normalizedFactors_prod_eq _ (fun P hP => (hs P hP).2),hmap]
  simp

theorem squarefree_monic_product (C : Polynomial K) (hm : C.Monic) (hs : Squarefree C) :
    (∏ P ∈ primeDivisors K C, P) = C := by
  classical
  have h := factor_product K C
  rw [hm.leadingCoeff,map_one,one_mul,factorSupport_eq_primeDivisors K C hm.ne_zero] at h
  calc
    _ = ∏ P ∈ primeDivisors K C, P ^ factorMultiplicity K C P := by
      apply Finset.prod_congr rfl
      intro P hp
      have hnodup := (squarefree_iff_nodup_normalizedFactors hm.ne_zero).mp hs
      have hp' : P ∈ normalizedFactors C := by
        have ht : P ∈ factorSupport K C := by
          rw [factorSupport_eq_primeDivisors K C hm.ne_zero]
          exact hp
        exact Multiset.mem_toFinset.mp ht
      have hc := Multiset.count_eq_one_of_mem hnodup hp'
      change P = P ^ (normalizedFactors C).count P
      rw [hc,pow_one]
    _ = C := h

def monicDivisors (f : Polynomial K) : Finset (Polynomial K) := by
  classical
  exact (Finset.range (f.natDegree+1)).biUnion
    (fun j => (monics K j).filter (fun C => C ∣ f))

theorem monicDivisors_mem (f C : Polynomial K) (hf : f ≠ 0) :
    C ∈ monicDivisors K f ↔ C.Monic ∧ C ∣ f := by
  classical
  unfold monicDivisors
  constructor
  · intro hc
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hc
    exact ⟨((mem_monics_iff K j C).mp (Finset.mem_filter.mp hj).1).1,(Finset.mem_filter.mp hj).2⟩
  · rintro ⟨hm,hd⟩
    have hn := Polynomial.natDegree_le_of_dvd hd hf
    exact Finset.mem_biUnion.mpr ⟨C.natDegree,Finset.mem_range.mpr (by omega),
      Finset.mem_filter.mpr ⟨(mem_monics_iff K _ C).mpr ⟨hm,rfl⟩,hd⟩⟩

/-- Squarefree monic divisors correspond bijectively to subsets
of the distinct monic prime divisors. -/
def squarefreeDivisors (f : Polynomial K) : Finset (Polynomial K) := by
  classical
  exact (monicDivisors K f).filter Squarefree

def subsetProducts (f : Polynomial K) : Finset (Polynomial K) := by
  classical
  exact ((primeDivisors K f).powerset).image (fun t => ∏ P ∈ t,P)

theorem squarefree_divisor_image (f : Polynomial K) (hf : f ≠ 0) :
    squarefreeDivisors K f = subsetProducts K f := by
  classical
  unfold squarefreeDivisors subsetProducts
  ext C
  rw [Finset.mem_filter,Finset.mem_image]
  constructor
  · rintro ⟨hC,hs⟩
    obtain ⟨hm,hd⟩ := (monicDivisors_mem K f C hf).mp hC
    refine ⟨primeDivisors K C,Finset.mem_powerset.mpr ?_,squarefree_monic_product K C hm hs⟩
    intro P hp
    obtain ⟨hpm,hpi,hpd⟩ := primeDivisor_properties K C P hp
    exact (primeDivisor_mem_iff K P f hf hpm hpi).mpr (dvd_trans hpd hd)
  · rintro ⟨s,hs,rfl⟩
    have hp : ∀ P ∈ s, P.Monic ∧ Irreducible P ∧ P ∣ f :=
      fun P hP => primeDivisor_properties K f P (Finset.mem_powerset.mp hs hP)
    have hmon := Polynomial.monic_prod_of_monic s _ (fun P hP => (hp P hP).1)
    have hcop := completePrimes_pairwise K s (fun P hP => ⟨(hp P hP).1,(hp P hP).2.1⟩)
    exact ⟨(monicDivisors_mem K f _ hf).mpr ⟨hmon,
      Finset.prod_dvd_of_coprime (s := id) hcop (fun P hP => (hp P hP).2.2)⟩,
      squarefree_monic_prime_product K s (fun P hP => ⟨(hp P hP).1,(hp P hP).2.1.prime⟩)⟩

/-- The paper's Möbius-logarithmic divisor sum reduces to its exact
distinct-prime support, with no generating-series hypothesis. -/
theorem mobius_log_support (f : Polynomial K) (hf : f ≠ 0) :
    -(∑ C ∈ monicDivisors K f, mobius K C * (C.natDegree : ℝ)) =
      if (primeDivisors K f).card = 1 then
        (primeDivisors K f).sum (fun P => (P.natDegree : ℝ)) else 0 := by
  classical
  have hs : (∑ C ∈ squarefreeDivisors K f,
        mobius K C * (C.natDegree : ℝ)) =
      ∑ C ∈ monicDivisors K f, mobius K C * (C.natDegree : ℝ) := by
    unfold squarefreeDivisors
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro C _
    by_cases h : Squarefree C
    · simp [h]
    · simp [h,mobius]
  rw [← hs,squarefree_divisor_image K f hf,subsetProducts,Finset.sum_image]
  · have he : ∀ t ∈ (primeDivisors K f).powerset,
        mobius K (∏ P ∈ t,P) * ((∏ P ∈ t,P).natDegree : ℝ) =
        (-1 : ℝ)^t.card * t.sum (fun P => (P.natDegree : ℝ)) := by
      intro t ht
      have hp : ∀ P ∈ t, P.Monic ∧ Irreducible P := fun P hP =>
        let hh := primeDivisor_properties K f P (Finset.mem_powerset.mp ht hP)
        ⟨hh.1,hh.2.1⟩
      have hm := Polynomial.monic_prod_of_monic t _ (fun P hP => (hp P hP).1)
      have hsq := squarefree_monic_prime_product K t (fun P hP => ⟨(hp P hP).1,(hp P hP).2.prime⟩)
      have hd := Polynomial.natDegree_prod_of_monic (s := t) (f := fun P => P) (fun P hP => (hp P hP).1)
      unfold mobius
      rw [if_pos ⟨hm.ne_zero,hsq⟩,prime_product_support K t hp,hd,Nat.cast_sum]
    rw [Finset.sum_congr rfl he]
    exact alternating_weighted_subsets _ _
  · intro a ha b hb he
    have hpa : ∀ P ∈ a, P.Monic ∧ Irreducible P := fun P hP =>
      let hh := primeDivisor_properties K f P (Finset.mem_powerset.mp ha hP)
      ⟨hh.1,hh.2.1⟩
    have hpb : ∀ P ∈ b, P.Monic ∧ Irreducible P := fun P hP =>
      let hh := primeDivisor_properties K f P (Finset.mem_powerset.mp hb hP)
      ⟨hh.1,hh.2.1⟩
    dsimp only at he
    rw [← prime_product_support K a hpa,← prime_product_support K b hpb,he]

theorem vonMangoldt_support (f : Polynomial K) (hf : f.Monic) :
    vonMangoldt K f = if (primeDivisors K f).card = 1 then
      (primeDivisors K f).sum (fun P => (P.natDegree : ℝ)) else 0 := by
  classical
  by_cases hs : (primeDivisors K f).card = 1
  · obtain ⟨P,hP⟩ := Finset.card_eq_one.mp hs
    have hp := primeDivisor_properties K f P (by rw [hP]; simp)
    have hF := factor_product K f
    have hS : factorSupport K f = {P} := (factorSupport_eq_primeDivisors K f hf.ne_zero).trans hP
    rw [hf.leadingCoeff,map_one,one_mul,hS,Finset.prod_singleton] at hF
    have he : 0 < factorMultiplicity K f P :=
      (multiplicity_positive_iff K f P hf.ne_zero hp.1 hp.2.1).mpr hp.2.2
    have hval := vonMangoldt_power K P hp.1 hp.2.1 _ he
    rw [hF] at hval
    simpa [hs,hP] using hval
  · rw [if_neg hs]
    by_contra hz
    obtain ⟨P,hm,hi,e,he,hpe⟩ := vonMangoldt_nonzero_power K f hz
    exact hs (by rw [← hpe,prime_power_support K P hm hi e he]; simp)

theorem mobius_log_identity (f : Polynomial K) (hf : f.Monic) :
    vonMangoldt K f = -(∑ C ∈ monicDivisors K f, mobius K C * (C.natDegree : ℝ)) := by
  rw [vonMangoldt_support K f hf,mobius_log_support K f hf.ne_zero]

#print axioms fieldSize_gt_one
#print axioms monic_shift
#print axioms monic_factor_mem
#print axioms monic_mul_mem
#print axioms prime_power_support
#print axioms vonMangoldt_power
#print axioms vonMangoldt_nonneg
#print axioms vonMangoldt_le_degree
#print axioms vonMangoldt_nonzero_power
#print axioms coprime_of_common_weight
#print axioms progression_reindex
#print axioms alternating_subsets
#print axioms alternating_weighted_subsets
#print axioms prime_product_support
#print axioms squarefree_monic_product
#print axioms monicDivisors_mem
#print axioms squarefree_divisor_image
#print axioms mobius_log_support
#print axioms vonMangoldt_support
#print axioms mobius_log_identity
end
end TwinGoldFqt
