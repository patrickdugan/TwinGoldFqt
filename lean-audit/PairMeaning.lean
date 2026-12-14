module
public import TwinGoldFqt.BettiBridge
@[expose] public section

/-! Explicit mathematical reading of the companion's two counts.
Use prime elements, WithBot degrees and ordered pairs satisfying one equation. -/
namespace TwinGoldFqt
open Polynomial
open scoped Classical
variable (K : Type*) [Field K] [Fintype K]

def primePairsAt (n : ℕ) (R : K[X] → K[X] → Prop) : Set (K[X] × K[X]) :=
  {z | z.1.Monic ∧ z.1.degree = n ∧ Prime z.1 ∧
       z.2.Monic ∧ z.2.degree = n ∧ Prime z.2 ∧ R z.1 z.2}

theorem ordered_prime_count (n : ℕ) (g : K[X] → K[X]) (R : K[X] → K[X] → Prop)
    (hg : ∀ f ∈ monics K n, g f ∈ monics K n) (hr : ∀ f t, R f t ↔ g f = t) :
    (primePairsAt K n R).ncard =
      ((monics K n).filter (fun f => Irreducible f ∧ Irreducible (g f))).card := by
  rw [← Set.ncard_coe_finset]
  apply Set.BijOn.ncard_eq (f := fun z => z.1)
  refine ⟨?_,?_,?_⟩
  · rintro ⟨a,b⟩ ⟨ma,da,pa,_,_,pb,h⟩
    have he : g a = b := (hr a b).mp h
    exact Finset.mem_filter.mpr ⟨(mem_monics_iff K _ _).mpr
      ⟨ma,natDegree_eq_of_degree_eq_some da⟩,pa.irreducible,he.symm ▸ pb.irreducible⟩
  · rintro ⟨a,b⟩ u ⟨c,d⟩ v (e : a = c)
    subst c
    exact Prod.ext rfl (((hr a b).mp u.2.2.2.2.2.2).symm.trans ((hr a d).mp v.2.2.2.2.2.2))
  · intro f hf
    obtain ⟨m,p,q⟩ := Finset.mem_filter.mp hf
    obtain ⟨a,b⟩ := (mem_monics_iff K _ _).mp m
    obtain ⟨c,d⟩ := (mem_monics_iff K _ _).mp (hg f m)
    refine ⟨(f,g f),⟨a,?_,p.prime,c,?_,q.prime,(hr _ _).mpr rfl⟩,rfl⟩
    · exact (degree_eq_natDegree a.ne_zero).trans (congrArg _ b)
    · exact (degree_eq_natDegree c.ne_zero).trans (congrArg _ d)

theorem difference_count (n : ℕ) (h : K[X]) (h0 : h ≠ 0) (hd : h.degree < n) :
    (primePairsAt K n (fun f g => g - f = h)).ncard =
      ((monics K n).filter (fun f => Irreducible f ∧ Irreducible (f+h))).card := by
  apply ordered_prime_count K n (fun f => f+h)
  · exact fun f m => monic_shift K n f h m ((natDegree_lt_iff_degree_lt h0).mpr hd)
  · intro f g
    rw [sub_eq_iff_eq_add, add_comm h, eq_comm]

theorem target_tail (n : ℕ) (T : K[X]) (hd : T.degree = n) (hl : T.leadingCoeff = 2) :
    T - (Polynomial.X^n+Polynomial.X^n) ∈ residues K n := by
  have d := natDegree_eq_of_degree_eq_some hd
  apply (mem_residues_iff K n _).mpr
  intro k hk
  rcases hk.eq_or_lt with rfl|lt
  · have e : T.coeff n = 2 := by rw [← d, coeff_natDegree, hl]
    simp [e,one_add_one_eq_two]
  · simp [coeff_eq_zero_of_natDegree_lt (d.trans_lt lt),coeff_X_pow,lt.ne']

theorem sum_count (n : ℕ) (T : K[X]) (hd : T.degree = n) (hl : T.leadingCoeff = 2) :
    (primePairsAt K n (fun f g => f+g = T)).ncard =
      ((monics K n).filter (fun f => Irreducible f ∧ Irreducible (T-f))).card := by
  let h := T - (Polynomial.X^n+Polynomial.X^n)
  have m := target_tail K n T hd hl
  apply ordered_prime_count K n (fun f => T-f)
  · intro f mf
    have e : goldbachTarget K n h = T := by unfold goldbachTarget h; ring
    exact e ▸ goldbach_partner_monic K n h f m mf
  · intro f g
    rw [sub_eq_iff_eq_add, add_comm g, eq_comm]

/-- The uniform estimates in terms of sets of ordered pairs. Each error
constant is fixed before the degree and the right-hand side of the equation. -/
theorem equation_counts_from_chowla (p : ℕ) [CharP K p] (hp : Nat.Prime p) (ho : Odd p)
    (hq : (600 * Real.exp 1 * (p : ℝ))^2 < (Fintype.card K : ℝ)) :
    (∃ c : ℝ, 0 < c ∧ ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ, ∀ h : K[X], h ≠ 0 → h.degree < n →
      |((primePairsAt K n (fun f g => g-f=h)).ncard : ℝ) -
       singularSeries K h * (Fintype.card K : ℝ)^n / (n:ℝ)^2| ≤
       A * Real.rpow (Fintype.card K) ((1-c)*(n:ℝ)) / (n:ℝ)^2) ∧
    (∃ c : ℝ, 0 < c ∧ ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ, 0 < n → ∀ T : K[X],
      T.degree = n → T.leadingCoeff = 2 →
      |((primePairsAt K n (fun f g => f+g=T)).ncard : ℝ) -
       singularSeries K T * (Fintype.card K : ℝ)^n / (n:ℝ)^2| ≤
       A * Real.rpow (Fintype.card K) ((1-c)*(n:ℝ)) / (n:ℝ)^2) := by
  obtain ⟨_,ht,hg⟩ := twin_and_goldbach_from_chowla K p ⟨hp,ho,hq⟩
  constructor
  · obtain ⟨c,cp,H⟩ := ht
    obtain ⟨A,hA,b⟩ := (twin_count_statement_iff K c).mp H
    refine ⟨c,cp,A,hA,fun n h h0 hd => ?_⟩
    rw [difference_count K n h h0 hd]
    exact b n h ⟨h0,(natDegree_lt_iff_degree_lt h0).mpr hd⟩
  · obtain ⟨c,cp,H⟩ := hg
    obtain ⟨A,hA,b⟩ := (goldbach_statement_iff K c).mp H
    refine ⟨c,cp,A,hA,fun n hn T hd hl => ?_⟩
    rw [sum_count K n T hd hl]
    let h := T - (Polynomial.X^n+Polynomial.X^n)
    have m := target_tail K n T hd hl
    have step := b n h hn m
    have e : Polynomial.X^n+Polynomial.X^n+h = T := by unfold h; ring
    dsimp only at step
    rw [e] at step
    exact step

#print axioms ordered_prime_count
#print axioms difference_count
#print axioms sum_count
#print axioms target_tail
#print axioms equation_counts_from_chowla
end TwinGoldFqt
