import TwinGoldFqt.SmallFactors

/-!
Page 6, fixed squarefree part: count sign patterns and bounded-degree
solutions without requiring CRT surjectivity. Equal sign patterns imply
equal residues modulo the product of the pairwise coprime prime powers.
The quotient by that monic product supplies the remaining coordinates.
-/
namespace TwinGoldFqt

noncomputable section

variable (K : Type*) [Field K] [Fintype K]

/-- A supplied factorization into distinct monic primes with positive
exponents. Existence of this record for each monic Q is a separate
factorization obligation. -/
structure PrimePowerFactorization (Q : Polynomial K) where
  primes : Finset (Polynomial K)
  exponent : Polynomial K → ℕ
  prime : ∀ P ∈ primes, P.Monic ∧ Prime P
  positive : ∀ P ∈ primes, 0 < exponent P
  product_eq : (∏ P ∈ primes, P ^ exponent P) = Q

theorem primePower_dvd (Q : Polynomial K) (F : PrimePowerFactorization K Q)
    (P : Polynomial K) (hP : P ∈ F.primes) : P ^ F.exponent P ∣ Q := by
  calc
    P ^ F.exponent P ∣ ∏ R ∈ F.primes, R ^ F.exponent R :=
      Finset.dvd_prod_of_mem (fun P => P ^ F.exponent P) hP
    _ = Q := F.product_eq

theorem primePower_primes_subset (Q : Polynomial K) (hQ : Q ≠ 0)
    (F : PrimePowerFactorization K Q) : F.primes ⊆ primeDivisors K Q := by
  classical
  intro P hP
  have hp := F.prime P hP
  have hpQ : P ∣ Q := by
    have hpow : P ∣ P ^ F.exponent P := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 1 ≤ F.exponent P from F.positive P hP)
      rw [hk, pow_add, pow_one]
      exact dvd_mul_right _ _
    exact dvd_trans hpow (primePower_dvd K Q F P hP)
  have hdeg := Polynomial.natDegree_le_of_dvd hpQ hQ
  unfold primeDivisors
  exact Finset.mem_biUnion.mpr ⟨P.natDegree, Finset.mem_range.mpr (by omega),
    Finset.mem_filter.mpr ⟨(mem_monics_iff K _ _).mpr ⟨hp.1, rfl⟩,
      hp.2.irreducible, hpQ⟩⟩

theorem primePower_pairwise (Q : Polynomial K) (F : PrimePowerFactorization K Q) :
    (F.primes : Set (Polynomial K)).Pairwise
      (fun P R => IsCoprime (P ^ F.exponent P) (R ^ F.exponent R)) := by
  intro P hP R hR hne
  have hp := F.prime P hP
  have hr := F.prime R hR
  rcases hp.2.irreducible.isCoprime_or_dvd R with hc | hd
  · exact hc.pow
  · have hassoc := (hp.2.irreducible.dvd_irreducible_iff_associated hr.2.irreducible).mp hd
    exact (hne (Polynomial.eq_of_monic_of_associated hp.1 hr.1 hassoc)).elim

def signCode (Q : Polynomial K) (F : PrimePowerFactorization K Q)
    (Y0 Y : Polynomial K) : F.primes → Bool := by
  classical
  exact fun P => if (P : Polynomial K) ^ F.exponent P ∣ Y - Y0 then true else false

theorem local_sign_of_congruences (Q C V Y Y0 : Polynomial K)
    (F : PrimePowerFactorization K Q)
    (hC : Squarefree C) (hY : Q ^ 2 ∣ C * Y ^ 2 - V)
    (hY0 : Q ^ 2 ∣ C * Y0 ^ 2 - V) (P : Polynomial K) (hP : P ∈ F.primes) :
    P ^ F.exponent P ∣ Y - Y0 ∨ P ^ F.exponent P ∣ Y + Y0 := by
  have hp := (F.prime P hP).2
  have hsq : ¬ P ^ 2 ∣ C := by
    intro hd
    exact hp.irreducible.not_isUnit (hC P (by simpa only [pow_two] using hd))
  have hdiv : P ^ (2 * F.exponent P) ∣ Q ^ 2 := by
    obtain ⟨U, hU⟩ := primePower_dvd K Q F P hP
    refine ⟨U ^ 2, ?_⟩
    calc
      Q ^ 2 = (P ^ F.exponent P * U) ^ 2 :=
        congrArg (fun x : Polynomial K => x ^ 2) hU
      _ = P ^ (2 * F.exponent P) * U ^ 2 := by
        rw [mul_pow, show 2 * F.exponent P = F.exponent P * 2 by omega, pow_mul]
  have hdiff : Q ^ 2 ∣ C * (Y ^ 2 - Y0 ^ 2) := by
    convert dvd_sub hY hY0 using 1 <;> ring
  exact square_congruence_sign P C Y Y0 hp hsq (F.exponent P)
    (F.positive P hP) (dvd_trans hdiv hdiff)

/-- CRT uniqueness: equality of the sign vectors suffices to force
congruence modulo Q. No existence of every sign vector is needed. -/
theorem signCode_dvd_sub (Q C V Y0 Y Z : Polynomial K)
    (F : PrimePowerFactorization K Q) (hC : Squarefree C)
    (h0 : Q ^ 2 ∣ C * Y0 ^ 2 - V)
    (hY : Q ^ 2 ∣ C * Y ^ 2 - V) (hZ : Q ^ 2 ∣ C * Z ^ 2 - V)
    (hcode : signCode K Q F Y0 Y = signCode K Q F Y0 Z) :
    Q ∣ Y - Z := by
  classical
  rw [← F.product_eq]
  apply Finset.prod_dvd_of_coprime (s := fun P => P ^ F.exponent P)
    (primePower_pairwise K Q F)
  intro P hP
  have hc := congrFun hcode ⟨P,hP⟩
  unfold signCode at hc
  change (if P ^ F.exponent P ∣ Y - Y0 then true else false) =
    (if P ^ F.exponent P ∣ Z - Y0 then true else false) at hc
  by_cases hy : P ^ F.exponent P ∣ Y - Y0
  · have hz : P ^ F.exponent P ∣ Z - Y0 := by
      by_contra hn
      simp [hy, hn] at hc
    convert dvd_sub hy hz using 1 <;> ring
  · have hz : ¬ P ^ F.exponent P ∣ Z - Y0 := by
      intro hz
      simp [hy, hz] at hc
    have hy' := (local_sign_of_congruences K Q C V Y Y0 F hC hY h0 P hP).resolve_left hy
    have hz' := (local_sign_of_congruences K Q C V Z Y0 F hC hZ h0 P hP).resolve_left hz
    convert dvd_sub hy' hz' using 1 <;> ring

/-- The number of bounded-degree solutions of a fixed quadratic
congruence is at most 2^omega(Q) q^(floor(d/2)+1).
The extra q allows all degrees up to and including the endpoint. -/
theorem quadratic_congruence_count (Q C V : Polynomial K)
    (hQ : Q.Monic) (hC : Squarefree C) (F : PrimePowerFactorization K Q)
    (d : ℕ) (S : Finset (Polynomial K))
    (hdeg : ∀ Y ∈ S, Y.natDegree ≤ Q.natDegree + d / 2)
    (hcong : ∀ Y ∈ S, Q ^ 2 ∣ C * Y ^ 2 - V) :
    S.card ≤ 2 ^ (primeDivisors K Q).card * Fintype.card K ^ (d/2+1) := by
  classical
  by_cases hs : S.Nonempty
  · obtain ⟨Y0,h0⟩ := hs
    let T : Finset ((F.primes → Bool) × Polynomial K) :=
      Finset.univ ×ˢ residues K (d/2+1)
    let enc : Polynomial K → ((F.primes → Bool) × Polynomial K) :=
      fun Y => (signCode K Q F Y0 Y, Y /ₘ Q)
    have hm : ∀ Y ∈ S, enc Y ∈ T := by
      intro Y hY
      apply Finset.mem_product.mpr
      refine ⟨Finset.mem_univ _, (mem_residues_iff K _ _).mpr ?_⟩
      intro j hj
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      rw [Polynomial.natDegree_divByMonic _ hQ]
      have hh := hdeg Y hY
      omega
    have hinj : (S : Set (Polynomial K)).InjOn enc := by
      intro Y hY Z hZ he
      have hcode : signCode K Q F Y0 Y = signCode K Q F Y0 Z :=
        congrArg Prod.fst he
      have hdiv : Y /ₘ Q = Z /ₘ Q := congrArg Prod.snd he
      have hmod := Polynomial.modByMonic_eq_of_dvd_sub hQ
        (signCode_dvd_sub K Q C V Y0 Y Z F hC (hcong Y0 h0)
          (hcong Y hY) (hcong Z hZ) hcode)
      calc
        Y = Y %ₘ Q + Q * (Y /ₘ Q) := (Polynomial.modByMonic_add_div Y hQ).symm
        _ = Z %ₘ Q + Q * (Z /ₘ Q) := by rw [hmod,hdiv]
        _ = Z := Polynomial.modByMonic_add_div Z hQ
    have hc := Finset.card_le_card_of_injOn enc hm hinj
    have hT : T.card = 2 ^ F.primes.card * Fintype.card K ^ (d/2+1) := by
      simp only [T, Finset.card_product, Finset.card_univ, Fintype.card_fun,
        Fintype.card_coe, Fintype.card_bool, residues_card]
    rw [hT] at hc
    exact hc.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
      (Finset.card_le_card (primePower_primes_subset K Q hQ.ne_zero F))))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    simp

/-- A general finite counting lemma used twice in the degree-bin
argument: first over exceptional factors and scalar choices, then A. -/
theorem finite_label_count {ι β : Type*} [DecidableEq β]
    (S : Finset ι) (T : Finset β) (f : ι → β) (N : ℕ)
    (hm : ∀ i ∈ S, f i ∈ T)
    (hc : ∀ b ∈ T, (S.filter (fun i => f i = b)).card ≤ N) :
    S.card ≤ T.card * N := by
  have he : S.card = T.sum (fun b => (S.filter (fun i => f i = b)).card) :=
    Finset.card_eq_sum_card_fiberwise (fun i hi => hm i hi)
  rw [he]
  calc
    _ ≤ T.sum (fun _ => N) := Finset.sum_le_sum hc
    _ = _ := by simp [nsmul_eq_mul]

/-- Fixed A: the provided representation of each derivative has a
scalar, a subset of the exceptional primes, and a monic square root.
The representation must satisfy the actual D1 identity. The theorem
proves the count from these data; no bound on their multiplicity is
assumed. -/
structure FixedAData (Q H A V : Polynomial K) (d : ℕ) (S : Finset (Polynomial K)) where
  scalar : Polynomial K → K
  exceptional : Polynomial K → Finset (Polynomial K)
  root : Polynomial K → Polynomial K
  subset : ∀ r ∈ S, exceptional r ⊆ primeDivisors K H
  sqfree : ∀ r ∈ S,
    Squarefree (Polynomial.C (scalar r) * A * (∏ P ∈ exceptional r, P))
  rootDegree : ∀ r ∈ S, (root r).natDegree ≤ Q.natDegree + d/2
  identity : ∀ r ∈ S, Q^2*r + V =
    (Polynomial.C (scalar r) * A * (∏ P ∈ exceptional r, P)) * (root r)^2

theorem fixed_A_count (Q H A V : Polynomial K) (hQ : Q.Monic)
    (F : PrimePowerFactorization K Q) (d : ℕ) (S : Finset (Polynomial K))
    (D : FixedAData K Q H A V d S) :
    S.card ≤ Fintype.card K * 2^(primeDivisors K H).card *
      (2^(primeDivisors K Q).card * Fintype.card K^(d/2+1)) := by
  classical
  let T : Finset (K × Finset (Polynomial K)) :=
    Finset.univ ×ˢ (primeDivisors K H).powerset
  let f : Polynomial K → K × Finset (Polynomial K) := fun r => (D.scalar r,D.exceptional r)
  let N := 2^(primeDivisors K Q).card * Fintype.card K^(d/2+1)
  have hm : ∀ r ∈ S, f r ∈ T := by
    intro r hr
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_powerset.mpr (D.subset r hr)⟩
  have hc : ∀ b ∈ T, (S.filter (fun r => f r = b)).card ≤ N := by
    intro b hb
    let U := S.filter (fun r => f r = b)
    by_cases hU : U.Nonempty
    · obtain ⟨r0,hr0⟩ := hU
      let C := Polynomial.C b.1 * A * (∏ P ∈ b.2,P)
      have hid : ∀ r ∈ U, Q^2*r + V = C * (D.root r)^2 := by
        intro r hr
        have hh := Finset.mem_filter.mp hr
        have hscalar : D.scalar r = b.1 := congrArg Prod.fst hh.2
        have hG : D.exceptional r = b.2 := congrArg Prod.snd hh.2
        have he := D.identity r hh.1
        rw [hscalar,hG] at he
        exact he
      have hC : Squarefree C := by
        have hh := Finset.mem_filter.mp hr0
        have hscalar : D.scalar r0 = b.1 := congrArg Prod.fst hh.2
        have hG : D.exceptional r0 = b.2 := congrArg Prod.snd hh.2
        have he := D.sqfree r0 hh.1
        rw [hscalar,hG] at he
        exact he
      let Y := U.image D.root
      have hinj : (U : Set (Polynomial K)).InjOn D.root := by
        intro r hr r' hr' he
        have h1 := hid r hr
        have h2 := hid r' hr'
        rw [he, ← h2] at h1
        have h3 := add_right_cancel h1
        exact mul_left_cancel₀ (pow_ne_zero _ hQ.ne_zero) h3
      have hcard : Y.card = U.card := Finset.card_image_of_injOn hinj
      have hdeg : ∀ y ∈ Y, y.natDegree ≤ Q.natDegree + d/2 := by
        intro y hy
        obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hy
        exact D.rootDegree r (Finset.mem_filter.mp hr).1
      have hcong : ∀ y ∈ Y, Q^2 ∣ C*y^2 - V := by
        intro y hy
        obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hy
        exact ⟨r, by rw [← hid r hr]; ring⟩
      have hh := quadratic_congruence_count K Q C V hQ hC F d Y hdeg hcong
      rw [hcard] at hh
      exact hh
    · change U.card ≤ N
      rw [Finset.not_nonempty_iff_eq_empty.mp hU]
      simp
  have he := finite_label_count S T f N hm hc
  simpa only [T, Finset.card_product, Finset.card_univ, Finset.card_powerset,N] using he

#print axioms primePower_dvd
#print axioms primePower_primes_subset
#print axioms primePower_pairwise
#print axioms local_sign_of_congruences
#print axioms signCode_dvd_sub
#print axioms quadratic_congruence_count
#print axioms finite_label_count
#print axioms fixed_A_count

end
end TwinGoldFqt
