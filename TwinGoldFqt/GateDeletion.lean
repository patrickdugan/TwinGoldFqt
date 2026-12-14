import TwinGoldFqt.CharacterComparison

/-! Exact deletion of forbidden residue classes in the restricted and
complete averages. No geometric comparison is used for the deleted class. -/
namespace TwinGoldFqt
noncomputable section
attribute [local instance] Classical.propDecidable

theorem tail_nonnegative (M t : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ binomialTail M t x := by
  unfold binomialTail
  exact Finset.sum_nonneg fun i _ => by positivity

theorem tail_pascal (M t : ℕ) (x : ℝ) :
    binomialTail (M+1) t x = binomialTail M t x + x * binomialTail M (t-1) x := by
  let w := fun (m s i : ℕ) => if s-1 ≤ i then (m.choose i : ℝ)*x^i else 0
  have he (m s : ℕ) : binomialTail m s x = ∑ i ∈ Finset.range (m+1), w m s i := by
    rw [binomialTail,Finset.sum_filter]
  have h0 : w (M+1) t 0 = w M t 0 := by simp [w]
  have hs (i : ℕ) : w (M+1) t (i+1) = w M t (i+1) + x * w M (t-1) i := by
    have hh : t-1-1 ≤ i ↔ t-1 ≤ i+1 := by omega
    simp only [w,hh,Nat.choose_succ_succ',Nat.cast_add,pow_succ]
    split_ifs <;> ring
  have hz : w M t (M+1) = 0 := by simp [w]
  have hpad : (∑ i ∈ Finset.range (M+1), w M t i) =
      ∑ i ∈ Finset.range (M+1+1), w M t i := by rw [Finset.sum_range_succ _ (M+1),hz,add_zero]
  rw [he,he,he,hpad,Finset.sum_range_succ' _ (M+1),Finset.sum_range_succ' (w M t) (M+1)]
  simp_rw [h0,hs,Finset.sum_add_distrib,← Finset.mul_sum]
  ring

theorem tail_mono_budget (M N t : ℕ) (x : ℝ) (hx : 0 ≤ x) (h : M ≤ N) :
    binomialTail M t x ≤ binomialTail N t x := by
  induction N, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    rw [tail_pascal]
    exact ih.trans (le_add_of_nonneg_right (mul_nonneg hx (tail_nonnegative _ _ _ hx)))

theorem tail_at_zero (M : ℕ) (x : ℝ) (hx : 0 ≤ x) : 1 ≤ binomialTail M 0 x := by
  have h := tail_mono_budget 0 M 0 x hx (Nat.zero_le _)
  simpa [binomialTail] using h

/-- Keep the terms selecting none or all of e conjugate labels. -/
theorem tail_block (M e t : ℕ) (x : ℝ) (hx : 0 ≤ x) (he : 0 < e) :
    binomialTail M t x + x^e * binomialTail M (t-e) x ≤ binomialTail (M+e) t x := by
  induction e, he using Nat.le_induction generalizing t with
  | base => rw [pow_one,tail_pascal]
  | succ e he ih =>
    have h := (le_add_of_nonneg_left (tail_nonnegative M (t-1) x hx)).trans (ih (t-1))
    rw [← Nat.add_assoc,tail_pascal,pow_succ',mul_assoc,show t-(e+1) = t-1-e by omega]
    exact add_le_add (tail_mono_budget M _ _ _ hx (by omega)) (mul_le_mul_of_nonneg_left h hx)

variable (K : Type*) [Field K] [Fintype K]

def lowMean (t : ℕ) (F : Polynomial K → ℝ) : ℝ :=
  (∑ z ∈ residues K t, F z) / fieldSize K ^ t

theorem lowMean_abs (t : ℕ) (F : Polynomial K → ℝ) (h : ∀ z, |F z| ≤ 1) :
    |lowMean K t F| ≤ 1 := by
  have hq : 0 < fieldSize K := lt_trans zero_lt_one (fieldSize_gt_one K)
  rw [lowMean,abs_div,abs_of_pos (pow_pos hq _)]
  apply (div_le_iff₀ (pow_pos hq _)).mpr
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _z ∈ residues K t, (1 : ℝ) := Finset.sum_le_sum fun z _ => h z
    _ = _ := by simp [residues_card,fieldSize]

theorem residue_degree_iff (t : ℕ) (z : Polynomial K) :
    z ∈ residues K t ↔ z.degree < (t : WithBot ℕ) :=
  (mem_residues_iff K t z).trans (Polynomial.degree_lt_iff_coeff_zero z t).symm

theorem residue_inclusion (s t : ℕ) (z : Polynomial K) (h : s ≤ t) (hz : z ∈ residues K s) :
    z ∈ residues K t :=
  (mem_residues_iff K t z).mpr fun i hi => (mem_residues_iff K s z).mp hz i (h.trans hi)

/-! Auxiliary prime separation for an averaged approach. This changes the
derivative partition itself. It makes no assertion about a single old fiber. -/

theorem auxiliary_cross (Q B u v R a r : Polynomial K) :
    (Q*R)^2 * derivativeNumerator K (B*R) (v+B*a) r -
    (B*R)^2 * derivativeNumerator K (Q*R) (u+Q*a) r =
    R^2 * derivativeOffset K (Q*B*R) (Q*v-B*u) := by
  simp only [derivativeNumerator,derivativeOffset,Polynomial.derivative_add,
    Polynomial.derivative_sub,Polynomial.derivative_mul]
  ring

theorem auxiliary_cross_ne_zero (Q B T R : Polynomial K)
    (hi : Irreducible R) (hc : IsCoprime R (Q*B*T)) :
    R^2 * derivativeOffset K (Q*B*R) T ≠ 0 := by
  apply mul_ne_zero (pow_ne_zero _ hi.ne_zero)
  have hs := PerfectField.separable_iff_squarefree.mpr hi.squarefree
  have hp := (Polynomial.separable_def R).mp hs
  intro hz
  unfold derivativeOffset at hz
  rw [Polynomial.derivative_mul] at hz
  have hd : R ∣ (Q*B*T)*R.derivative := by
    refine ⟨Q*B*T.derivative - (Q*B).derivative*T,?_⟩
    linear_combination -hz
  exact hi.not_isUnit ((hc.mul_right hp).isUnit_of_dvd' dvd_rfl hd)

theorem auxiliary_common_dvd (Q B u v R a r L : Polynomial K)
    (h₁ : L ∣ derivativeNumerator K (Q*R) (u+Q*a) r)
    (h₂ : L ∣ derivativeNumerator K (B*R) (v+B*a) r) :
    L ∣ R^2 * derivativeOffset K (Q*B*R) (Q*v-B*u) := by
  rw [← auxiliary_cross K Q B u v R a r]
  exact dvd_sub (dvd_mul_of_dvd_right h₂ _) (dvd_mul_of_dvd_right h₁ _)

theorem derivative_probe (p : ℕ) [CharP K p] (W z : Polynomial K) :
    (W + Polynomial.X*z^p).derivative = W.derivative + z^p := by
  rw [Polynomial.derivative_add,Polynomial.derivative_mul,Polynomial.derivative_X,
    Polynomial.derivative_pow,CharP.cast_eq_zero K p]
  simp

/-- A large squarefree divisor imposes independent conditions on the
derivative. Count monic parameters directly by injecting (good W, z)
into all parameters via W + X z^p. No distribution hypothesis is used. -/
theorem derivative_divisor_count (p d s : ℕ) [CharP K p] (hp : p.Prime)
    (A u L : Polynomial K) (hm : L.Monic) (hs : Squarefree L) (hc : IsCoprime L A)
    (hsL : s ≤ L.natDegree) (hd : 1+s*p < d) :
    ((monics K d).filter (fun W => L ∣ derivativeNumerator K A u W.derivative)).card *
      Fintype.card K ^ s ≤ Fintype.card K ^ d := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  let S := (monics K d).filter (fun W => L ∣ derivativeNumerator K A u W.derivative)
  let f := fun x : Polynomial K × Polynomial K => x.1 + Polynomial.X*x.2^p
  have hmem : ∀ x ∈ S ×ˢ residues K s, f x ∈ monics K d := by
    intro x hx
    obtain ⟨hw,hz⟩ := Finset.mem_product.mp hx
    apply monic_shift K d x.1 _ (Finset.mem_filter.mp hw).1
    apply lt_of_le_of_lt Polynomial.natDegree_mul_le
    rw [Polynomial.natDegree_X,Polynomial.natDegree_pow]
    have hdeg := residue_natDegree_le K s x.2 hz
    have hmul := Nat.mul_le_mul_right p hdeg
    rw [Nat.mul_comm p]
    omega
  have hinj : (↑(S ×ˢ residues K s) : Set (Polynomial K × Polynomial K)).InjOn f := by
    rintro ⟨W,z⟩ hx ⟨V,y⟩ hy he
    obtain ⟨hw,hz⟩ := Finset.mem_product.mp hx
    obtain ⟨hv,hy'⟩ := Finset.mem_product.mp hy
    change W + Polynomial.X*z^p = V + Polynomial.X*y^p at he
    have hder := congrArg (fun U : Polynomial K => U.derivative) he
    change (W + Polynomial.X*z^p).derivative = (V + Polynomial.X*y^p).derivative at hder
    rw [derivative_probe K p,derivative_probe K p] at hder
    have hdiv : L ∣ A^2*(z^p-y^p) := by
      have hu : L ∣ derivativeNumerator K A u V.derivative - derivativeNumerator K A u W.derivative :=
        dvd_sub (Finset.mem_filter.mp hv).2 (Finset.mem_filter.mp hw).2
      unfold derivativeNumerator at hu
      convert hu using 1
      linear_combination A^2*hder
    have hpow : L ∣ z^p-y^p := (hc.pow_right (n := 2)).dvd_of_dvd_mul_left hdiv
    have hzy : L ∣ z-y := by
      apply (hs.dvd_pow_iff_dvd hp.ne_zero).mp
      rw [sub_pow_char]
      exact hpow
    have hz' := residue_inclusion K s L.natDegree z hsL hz
    have hy'' := residue_inclusion K s L.natDegree y hsL hy'
    have hEq := (residue_remainder_unique K L z z hm hz' (by simp)).symm.trans
      (residue_remainder_unique K L z y hm hy'' hzy)
    subst y
    exact Prod.ext (add_right_cancel he) rfl
  have h := Finset.card_le_card_of_injOn f hmem hinj
  rw [Finset.card_product,residues_card,monics_card] at h
  exact h

theorem residue_mul_iff (P z : Polynomial K) (hm : P.Monic) (s : ℕ) :
    P*z ∈ residues K (P.natDegree+s) ↔ z ∈ residues K s := by
  by_cases hz : z = 0
  · simp [hz,mem_residues_iff]
  rw [residue_degree_iff,residue_degree_iff,Polynomial.degree_eq_natDegree (mul_ne_zero hm.ne_zero hz),
    Polynomial.degree_eq_natDegree hz,Polynomial.natDegree_mul hm.ne_zero hz]
  exact_mod_cast (Nat.add_lt_add_iff_left :
    P.natDegree + z.natDegree < P.natDegree + s ↔ z.natDegree < s)

/-- Conditional expectation on one residue class. This includes s = 0. -/
theorem slice_mean (P a : Polynomial K) (hm : P.Monic) (ha : a ∈ residues K P.natDegree)
    (s : ℕ) (F : Polynomial K → ℝ) :
    lowMean K (P.natDegree+s) (fun z => if P ∣ z-a then F z else 0) =
      (1 / fieldSize K)^P.natDegree * lowMean K s (fun y => F (a+P*y)) := by
  classical
  have ha' := residue_inclusion K _ (P.natDegree+s) a (by omega) ha
  have he : (∑ y ∈ residues K s, F (a+P*y)) =
      ∑ z ∈ (residues K (P.natDegree+s)).filter (fun z => P ∣ z-a), F z := by
    apply Finset.sum_bij (fun y _ => a+P*y)
    · intro y hy
      exact Finset.mem_filter.mpr ⟨residues_add K _ _ _ ha'
        ((residue_mul_iff K P y hm s).mpr hy),by simp⟩
    · intro y _ z _ h
      exact mul_left_cancel₀ hm.ne_zero (add_left_cancel h)
    · intro z hz
      obtain ⟨hz, y,hy⟩ := Finset.mem_filter.mp hz
      have h := residues_sub K _ _ _ hz ha'
      rw [hy] at h
      exact ⟨y,(residue_mul_iff K P y hm s).mp h,by rw [← hy]; ring⟩
    · intros; rfl
  unfold lowMean
  rw [← Finset.sum_filter,← he,pow_add,div_pow,one_pow]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem slice_small (P a : Polynomial K) (hm : P.Monic) (t : ℕ) (ht : t ≤ P.natDegree)
    (F : Polynomial K → ℝ) (hF : ∀ z, |F z| ≤ 1) :
    |lowMean K t (fun z => if P ∣ z-a then F z else 0)| ≤ (1 / fieldSize K)^t := by
  classical
  let S := (residues K t).filter (fun z => P ∣ z-a)
  have hs : S.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro z hz y hy
    have hu (w : Polynomial K) (hw : w ∈ S) : a %ₘ P = w := by
      obtain ⟨hw,hd⟩ := Finset.mem_filter.mp hw
      apply residue_remainder_unique K P a w hm (residue_inclusion K _ _ _ ht hw)
      simpa only [neg_sub] using dvd_neg.mpr hd
    exact (hu z hz).symm.trans (hu y hy)
  have hq : 0 < fieldSize K := lt_trans zero_lt_one (fieldSize_gt_one K)
  rw [lowMean,← Finset.sum_filter,abs_div,abs_of_pos (pow_pos hq _),div_pow,one_pow]
  apply div_le_div_of_nonneg_right _ (pow_pos hq _).le
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _z ∈ S, (1 : ℝ) := Finset.sum_le_sum fun z _ => hF z
    _ = (S.card : ℝ) := by simp
    _ ≤ 1 := by exact_mod_cast hs

/-- Uniformity under affine substitutions is needed because the restriction
to a removed residue class replaces Z by a + P Y. The second mean can be
taken over any sufficiently long residue box. -/
def AffineComparison (M : ℕ) (F : Polynomial K → ℝ) : Prop :=
  (∀ z, |F z| ≤ 1) ∧
  ∀ A B : Polynomial K, ∀ t b : ℕ, 0 < t → M ≤ b →
    |lowMean K t (fun z => F (A+B*z)) - lowMean K b (fun z => F (A+B*z))| ≤
      2 * binomialTail M t (1/Real.sqrt (fieldSize K))

theorem affine_comparison_mono (M N : ℕ) (F : Polynomial K → ℝ) (h : M ≤ N)
    (H : AffineComparison K M F) : AffineComparison K N F := by
  refine ⟨H.1,?_⟩
  intro A B t b ht hb
  exact (H.2 A B t b ht (h.trans hb)).trans
    (mul_le_mul_of_nonneg_left (tail_mono_budget M N t _ (by positivity) h) (by norm_num))

theorem affine_comparison_one : AffineComparison K 0 (fun _ => 1) := by
  have hq : 0 < fieldSize K := lt_trans zero_lt_one (fieldSize_gt_one K)
  have he (t : ℕ) : lowMean K t (fun _ => 1) = 1 := by
    have hz := (pow_pos hq t).ne'
    simp only [lowMean,Finset.sum_const,nsmul_eq_mul,mul_one,residues_card,Nat.cast_pow]
    exact div_self hz
  refine ⟨by simp,?_⟩
  intro A B t b ht hb
  rw [he,he,sub_self,abs_zero]
  exact mul_nonneg (by norm_num) (tail_nonnegative _ _ _ (by positivity))

theorem affine_slice_difference (M : ℕ) (F : Polynomial K → ℝ) (H : AffineComparison K M F)
    (A B P a : Polynomial K) (hm : P.Monic) (ha : a ∈ residues K P.natDegree)
    (t b : ℕ) (hb : M+P.natDegree ≤ b) :
    let G := fun z => if P ∣ z-a then F (A+B*z) else 0
    |lowMean K t G - lowMean K b G| ≤
      2 * ((1/Real.sqrt (fieldSize K))^(min t P.natDegree) *
        binomialTail M (t-P.natDegree) (1/Real.sqrt (fieldSize K))) := by
  classical
  let q := fieldSize K
  let x := 1 / Real.sqrt q
  have hq : 1 < q := fieldSize_gt_one K
  have hq0 : 0 < q := by linarith
  have hx : 0 ≤ x := by unfold x; positivity
  have hratio : 1 / q ≤ x := by
    apply one_div_le_one_div_of_le (Real.sqrt_pos.mpr hq0)
    nlinarith [Real.sq_sqrt hq0.le]
  let R := fun z => F (A+B*z)
  let G := fun z => if P ∣ z-a then R z else 0
  let S := fun y => F ((A+B*a)+(B*P)*y)
  have hs (n : ℕ) (hn : P.natDegree ≤ n) :
      lowMean K n G = (1 / q)^P.natDegree * lowMean K (n-P.natDegree) S := by
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hn
    have he : (fun y => R (a+P*y)) = S := by
      funext y
      dsimp [R,S]
      congr 1
      ring
    rw [Nat.add_sub_cancel_left]
    exact (slice_mean K P a hm ha s R).trans (by rw [he])
  change |lowMean K t G - lowMean K b G| ≤
    2 * (x^(min t P.natDegree) * binomialTail M (t-P.natDegree) x)
  rw [hs b (by omega)]
  rcases le_or_gt t P.natDegree with ht|ht
  · have hsmall := slice_small K P a hm t ht R (fun z => H.1 _)
    have hlarge : |(1 / q)^P.natDegree * lowMean K (b-P.natDegree) S| ≤ x^t := by
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (1 / q)^P.natDegree)]
      apply (mul_le_of_le_one_right (by positivity) (lowMean_abs K _ S (fun z => H.1 _))).trans
      exact (pow_le_pow_of_le_one (by positivity : 0 ≤ 1 / q)
        (by rw [div_le_iff₀ hq0]; linarith) ht).trans (pow_le_pow_left₀ (by positivity) hratio _)
    rw [min_eq_left ht,Nat.sub_eq_zero_of_le ht]
    have hst := hsmall.trans (pow_le_pow_left₀ (by positivity : 0 ≤ 1 / q) hratio t)
    have hu := le_mul_of_one_le_right (pow_nonneg hx t) (tail_at_zero M x hx)
    apply (abs_sub _ _).trans
    linarith only [hst,hlarge,hu]
  · rw [hs t ht.le,← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (1 / q)^P.natDegree),
      min_eq_right ht.le]
    have hu : |lowMean K (t-P.natDegree) S - lowMean K (b-P.natDegree) S| ≤
        2 * binomialTail M (t-P.natDegree) x :=
      H.2 (A+B*a) (B*P) _ _ (by omega) (by omega)
    apply (mul_le_mul (pow_le_pow_left₀ (by positivity) hratio _) hu (abs_nonneg _) (pow_nonneg hx _)).trans
    exact le_of_eq (by ring)

theorem affine_delete_class (M : ℕ) (F : Polynomial K → ℝ) (H : AffineComparison K M F)
    (A B P a : Polynomial K) (hm : P.Monic) (hp : 0 < P.natDegree)
    (ha : a ∈ residues K P.natDegree) (t b : ℕ) (ht : 0 < t) (hb : M+P.natDegree ≤ b) :
    let G := fun z => if P ∣ z-a then 0 else F (A+B*z)
    |lowMean K t G - lowMean K b G| ≤
      2 * binomialTail (M+P.natDegree) t (1/Real.sqrt (fieldSize K)) := by
  classical
  let x := 1/Real.sqrt (fieldSize K)
  have hx : 0 ≤ x := by unfold x; positivity
  let R := fun z => F (A+B*z)
  let S := fun z => if P ∣ z-a then R z else 0
  let G := fun z => if P ∣ z-a then 0 else R z
  have he (n : ℕ) : lowMean K n G = lowMean K n R - lowMean K n S := by
    unfold lowMean
    rw [← sub_div,← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro z _
    dsimp [G,S]
    split_ifs <;> simp
  have hsum := tail_block M (min t P.natDegree) t x hx (by omega)
  rw [show t-min t P.natDegree = t-P.natDegree by omega] at hsum
  have hbound := hsum.trans (tail_mono_budget _ (M+P.natDegree) t x hx (by omega))
  change |lowMean K t G - lowMean K b G| ≤ 2 * binomialTail (M+P.natDegree) t x
  rw [he,he,sub_sub_sub_comm]
  apply (abs_sub _ _).trans
  exact (add_le_add (H.2 A B t b ht (by omega))
    (affine_slice_difference K M F H A B P a hm ha t b hb)).trans (by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left hbound (by norm_num))

/-- A forbidden residue costs its degree even when the affine multiplier
vanishes at that prime. In the latter case the gate is constant. -/
theorem affine_delete (M : ℕ) (F : Polynomial K → ℝ) (H : AffineComparison K M F)
    (P : Polynomial K) (hm : P.Monic) (hi : Irreducible P) (c : AdjoinRoot P) :
    AffineComparison K (M+P.natDegree) (fun z => if AdjoinRoot.mk P z = c then 0 else F z) := by
  classical
  letI : Fact (Irreducible P) := ⟨hi⟩
  let L := AdjoinRoot.mk P
  refine ⟨fun z => ?_,?_⟩
  · dsimp only
    split_ifs
    · simp
    · exact H.1 z
  intro A B t b ht hb
  by_cases hz : L B = 0
  · by_cases hc : L A = c
    · simp only [map_add,map_mul,show AdjoinRoot.mk P B = 0 from hz,zero_mul,add_zero,
        show AdjoinRoot.mk P A = c from hc,if_true,lowMean,Finset.sum_const_zero,zero_div,sub_self,abs_zero]
      exact mul_nonneg (by norm_num) (tail_nonnegative _ _ _ (by positivity))
    · simp only [map_add,map_mul,show AdjoinRoot.mk P B = 0 from hz,zero_mul,add_zero,
        if_neg (show AdjoinRoot.mk P A ≠ c from hc)]
      exact (affine_comparison_mono K M (M+P.natDegree) F (by omega) H).2 A B t b ht hb
  obtain ⟨f,hf⟩ := AdjoinRoot.mk_surjective ((c-L A)/L B)
  let a := f %ₘ P
  have he : L a = (c-L A)/L B :=
    (AdjoinRoot.mk_eq_mk.mpr (remainder_congr K P f hm)).symm.trans hf
  have hiff (z : Polynomial K) : AdjoinRoot.mk P (A+B*z) = c ↔ P ∣ z-a := by
    change L (A+B*z) = c ↔ P ∣ z-a
    rw [← AdjoinRoot.mk_eq_mk]
    change L (A+B*z) = c ↔ L z = L a
    rw [map_add,map_mul,he,eq_div_iff hz]
    constructor <;> intro h <;> linear_combination h
  simp_rw [hiff]
  exact affine_delete_class K M F H A B P a hm hi.natDegree_pos
    (residue_remainder_mem K P f hm) t b ht hb

/-- F is recovered from G by restoring deletions. The extra multiplier W
lets us apply this implication one factor at a time inside a product. -/
def Restores (m : ℕ) (F : Polynomial K → ℝ) (r : ℕ) (G : Polynomial K → ℝ) : Prop :=
  ∀ k (W : Polynomial K → ℝ), AffineComparison K (k+r) (fun z => W z * G z) →
    AffineComparison K (k+m) (fun z => W z * F z)

theorem restores_mul (m n r s : ℕ) (F H G J : Polynomial K → ℝ)
    (h : Restores K m F r G) (h' : Restores K n H s J) :
    Restores K (m+n) (fun z => F z * H z) (r+s) (fun z => G z * J z) := by
  intro k W hW
  have he : AffineComparison K (k+r+s) (fun z => W z * G z * J z) := by
    simpa only [Nat.add_assoc,mul_assoc] using hW
  have hf := h' (k+r) (fun z => W z * G z) he
  have hg : AffineComparison K (k+n+r) (fun z => W z * H z * G z) := by
    simpa only [Nat.add_right_comm,mul_right_comm] using hf
  have hu := h (k+n) (fun z => W z * H z) hg
  rw [← Nat.add_assoc,Nat.add_right_comm k m n]
  simp only [mul_assoc] at hu
  simpa only [mul_comm (H _) (F _)] using hu

theorem restores_prod {ι : Type*} (S : Finset ι) (m r : ι → ℕ)
    (F G : ι → Polynomial K → ℝ) (h : ∀ i ∈ S, Restores K (m i) (F i) (r i) (G i)) :
    Restores K (∑ i ∈ S, m i) (fun z => ∏ i ∈ S, F i z)
      (∑ i ∈ S, r i) (fun z => ∏ i ∈ S, G i z) := by
  classical
  induction S using Finset.induction_on with
  | empty => intro k W hW; exact hW
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi,Finset.prod_insert hi]
    exact restores_mul K _ _ _ _ _ _ _ _ (h i (Finset.mem_insert_self _ _))
      (ih (fun a ha => h a (Finset.mem_insert_of_mem ha)))

theorem restores_gate (m r : ℕ) (F G : Polynomial K → ℝ) (h : Restores K m F r G)
    (P : Polynomial K) (hm : P.Monic) (hi : Irreducible P) (a : AdjoinRoot P) :
    Restores K (m+P.natDegree) (fun z => if AdjoinRoot.mk P z = a then 0 else F z) r G := by
  intro k W hW
  have he := affine_delete K _ _ (h k W hW) P hm hi a
  simpa only [Nat.add_assoc,mul_ite,mul_zero] using he

local instance gateFintype (P : Polynomial K) [Fact P.Monic] :
    Fintype (AdjoinRoot P) := quotientFintype K P Fact.out
local instance gateDecidableEq (P : Polynomial K) :
    DecidableEq (AdjoinRoot P) := Classical.decEq _

section Local
variable (P : Polynomial K) [Fact P.Monic] [Fact (Irreducible P)]

def rootPower (a : AdjoinRoot P) (e : ℕ) (z : Polynomial K) : ℝ :=
  (quadraticChar (AdjoinRoot P) (AdjoinRoot.mk P z - a) ^ e : ℤ)

theorem restores_power (a : AdjoinRoot P) (e : ℕ) :
    Restores K ((if 0 < e then 1 else 0)*P.natDegree) (rootPower K P a e)
      ((e%2)*P.natDegree) (rootPower K P a (e%2)) := by
  by_cases hz : e = 0
  · subst e
    simp only [Nat.zero_mod,lt_self_iff_false,if_false]
    intro k W hW
    exact hW
  have he : 0 < e := Nat.pos_of_ne_zero hz
  rw [if_pos he,one_mul]
  rcases Nat.mod_two_eq_zero_or_one e with hr|hr
  · rw [hr,zero_mul]
    have hw : rootPower K P a e = fun z => if AdjoinRoot.mk P z = a then 0 else rootPower K P a 0 z := by
      funext z
      simp only [rootPower,character_positive_power _ _ e he,hr,zero_ne_one,if_false,
        sub_eq_zero,pow_zero]
      split_ifs <;> simp
    rw [hw]
    simpa only [zero_add] using restores_gate K 0 0 (rootPower K P a 0) (rootPower K P a 0)
      (fun k W hW => hW) P Fact.out Fact.out a
  · rw [hr,one_mul]
    have hw : rootPower K P a e = rootPower K P a 1 := by
      funext z
      simp only [rootPower,character_positive_power _ _ e he,hr,if_true,pow_one]
      split_ifs with h
      · simp [h,quadraticChar_zero]
      · rfl
    rw [hw]
    intro k W hW
    exact hW

/-- The remaining exponents are zero or one. At coincident roots combine
the exponents first so that cancellation of two odd powers retains a gate. -/
def oddPair (a b : AdjoinRoot P) (e f : ℕ) : ℕ × (Polynomial K → ℝ) :=
  if a = b then (((e+f)%2)*P.natDegree,rootPower K P a ((e+f)%2))
  else (((e%2)+(f%2))*P.natDegree,fun z => rootPower K P a (e%2) z * rootPower K P b (f%2) z)

theorem restores_pair (a b : AdjoinRoot P) (e f : ℕ) :
    Restores K (((if 0 < e then 1 else 0)+(if 0 < f then 1 else 0))*P.natDegree)
      (fun z => rootPower K P a e z * rootPower K P b f z)
      (oddPair K P a b e f).1 (oddPair K P a b e f).2 := by
  unfold oddPair
  by_cases hab : a = b
  · subst b
    rw [if_pos rfl]
    have he : (fun z => rootPower K P a e z * rootPower K P a f z) = rootPower K P a (e+f) := by
      funext z
      simp only [rootPower,pow_add,Int.cast_mul]
    rw [he]
    intro k W hW
    refine affine_comparison_mono K _ _ _ ?_ (restores_power K P a (e+f) k W hW)
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by split_ifs <;> omega)) _
  · rw [if_neg hab]
    simp only [add_mul]
    exact restores_mul K _ _ _ _ _ _ _ _ (restores_power K P a e) (restores_power K P b f)

theorem restores_local (a b : AdjoinRoot P) (e f : ℕ) (T : Polynomial K) (hT : T ≠ 0) :
    Restores K (((if 0 < e then 1 else 0)+(if 0 < f then 1 else 0)+
      divisorIndicator K T P)*P.natDegree)
      (fun z => (localWeight (AdjoinRoot P) a b e f (if P ∣ T then some a else none)
        (AdjoinRoot.mk P z) : ℝ))
      (oddPair K P a b e f).1 (oddPair K P a b e f).2 := by
  have h := restores_pair K P a b e f
  have hm : P.Monic := Fact.out
  have hi : Irreducible P := Fact.out
  unfold divisorIndicator
  simp only [primeDivisor_mem_iff K P T hT hm hi]
  by_cases hd : P ∣ T
  · rw [if_pos hd,add_mul,one_mul]
    have hc := restores_gate K _ _ _ _ h P hm hi a
    simpa only [localWeight,if_pos hd,Option.some.injEq,eq_comm (a := a),Int.cast_ite,
      Int.cast_zero,Int.cast_mul,rootPower] using hc
  · simp only [if_neg hd,add_zero,localWeight,reduceCtorEq,if_false,Int.cast_mul]
    exact h

end Local

/-- A pointwise bound and a genuine period of degree at most m.
The period need not be minimal or squarefree. -/
def BoundedPeriod (m : ℕ) (F : Polynomial K → ℝ) : Prop :=
  (∀ z, |F z| ≤ 1) ∧ ∃ D : Polynomial K, D.Monic ∧ D.natDegree ≤ m ∧
    ∀ u v, D ∣ u-v → F u = F v

theorem period_one : BoundedPeriod K 0 (fun _ => 1) :=
  ⟨by simp,1,Polynomial.monic_one,by simp,fun _ _ _ => rfl⟩

theorem period_mul (m n : ℕ) (F G : Polynomial K → ℝ)
    (h : BoundedPeriod K m F) (g : BoundedPeriod K n G) :
    BoundedPeriod K (m+n) (fun z => F z * G z) := by
  obtain ⟨hf,D,hd,hdm,hu⟩ := h
  obtain ⟨hg,E,he,hen,hv⟩ := g
  refine ⟨?_,D*E,hd.mul he,by rw [hd.natDegree_mul he]; exact Nat.add_le_add hdm hen,?_⟩
  · intro z
    rw [abs_mul]
    exact (mul_le_mul (hf z) (hg z) (abs_nonneg _) zero_le_one).trans (by norm_num)
  · intro u v h
    change F u * G u = F v * G v
    rw [hu u v (dvd_trans (dvd_mul_right D E) h),hv u v (dvd_trans (dvd_mul_left E D) h)]

theorem period_prod {ι : Type*} (S : Finset ι) (R : ι → ℕ × (Polynomial K → ℝ))
    (h : ∀ i ∈ S, BoundedPeriod K (R i).1 (R i).2) :
    BoundedPeriod K (∑ i ∈ S, (R i).1) (fun z => ∏ i ∈ S, (R i).2 z) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using period_one K
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi,Finset.prod_insert hi]
    exact period_mul K _ _ _ _ (h i (Finset.mem_insert_self _ _))
      (ih fun a ha => h a (Finset.mem_insert_of_mem ha))

theorem mean_periodic (m : ℕ) (F : Polynomial K → ℝ) (h : BoundedPeriod K m F)
    (A B : Polynomial K) (b : ℕ) (hb : m ≤ b) :
    lowMean K b (fun z => F (A+B*z)) = lowMean K m (fun z => F (A+B*z)) := by
  obtain ⟨_,D,hd,hm,hper⟩ := h
  choose rep hrep using (fun x : AdjoinRoot D => AdjoinRoot.mk_surjective x)
  let G := fun x : AdjoinRoot D => F (A+B*rep x)
  have he : (fun z => F (A+B*z)) = fun z => G (AdjoinRoot.mk D z) := by
    funext z
    apply hper
    have hu : D ∣ z - rep (AdjoinRoot.mk D z) := AdjoinRoot.mk_eq_mk.mp (hrep _).symm
    rw [add_sub_add_left_eq_sub,← mul_sub]
    exact dvd_mul_of_dvd_right hu _
  rw [he]
  exact (residue_quotient_average K D hd b (hm.trans hb) G).trans
    (residue_quotient_average K D hd m hm G).symm

/-- Finite range of the comparison after removing the gates. -/
def InteriorComparison (m : ℕ) (F : Polynomial K → ℝ) : Prop :=
  ∀ A B : Polynomial K, ∀ t : ℕ, 1 < t → t < m →
    |lowMean K t (fun z => F (A+B*z)) - lowMean K m (fun z => F (A+B*z))| ≤
      2 * binomialTail m t (1/Real.sqrt (fieldSize K))

theorem affine_of_interior (m : ℕ) (F : Polynomial K → ℝ) (h : BoundedPeriod K m F)
    (H : InteriorComparison K m F) : AffineComparison K m F := by
  refine ⟨h.1,?_⟩
  intro A B t b ht hb
  rw [mean_periodic K m F h A B b hb]
  rcases le_or_gt m t with hmt|hmt
  · rw [mean_periodic K m F h A B t hmt,sub_self,abs_zero]
    exact mul_nonneg (by norm_num) (tail_nonnegative _ _ _ (by positivity))
  by_cases ht' : 1 < t
  · exact H A B t ht' hmt
  have he : t = 1 := by omega
  subst t
  have h1 : 1 ≤ binomialTail m 1 (1/Real.sqrt (fieldSize K)) := by
    simpa only [binomialTail,Nat.sub_self,Nat.zero_sub] using
      tail_at_zero m (1/Real.sqrt (fieldSize K)) (by positivity)
  apply (abs_sub _ _).trans
  have hbnd (s : ℕ) := lowMean_abs K s (fun z => F (A+B*z)) (fun z => h.1 _)
  exact (add_le_add (hbnd 1) (hbnd m)).trans (by linarith)

theorem period_rootPower (P : Polynomial K) [Fact P.Monic] [Fact (Irreducible P)]
    (a : AdjoinRoot P) (e : ℕ) :
    BoundedPeriod K (e*P.natDegree) (rootPower K P a e) := by
  by_cases hz : e = 0
  · subst e
    have hzero : rootPower K P a 0 = fun _ => 1 := by
      funext z
      simp [rootPower]
    rw [zero_mul,hzero]
    exact period_one K
  have hd : P.natDegree ≤ e * P.natDegree := by
    simpa only [one_mul] using Nat.mul_le_mul_right P.natDegree (show 1 ≤ e by omega)
  refine ⟨?_,P,Fact.out,hd,?_⟩
  · intro z
    unfold rootPower
    rw [← Int.cast_abs]
    have hb := pow_le_pow_left₀ (abs_nonneg _)
      (quadratic_abs_le_one (AdjoinRoot P) (AdjoinRoot.mk P z - a)) e
    rw [← abs_pow,one_pow] at hb
    exact_mod_cast hb
  · intro u v h
    unfold rootPower
    rw [AdjoinRoot.mk_eq_mk.mpr h]

theorem period_oddPair (P : Polynomial K) [Fact P.Monic] [Fact (Irreducible P)]
    (a b : AdjoinRoot P) (e f : ℕ) :
    BoundedPeriod K (oddPair K P a b e f).1 (oddPair K P a b e f).2 := by
  unfold oddPair
  split_ifs
  · exact period_rootPower K P a _
  · simp only [add_mul]
    exact period_mul K _ _ _ _ (period_rootPower K P a _) (period_rootPower K P b _)

variable [DecidableEq K]

/-- Keep only the odd, merged roots in the two actual families. -/
def oddFiberAt (P Q B u v W D E : Polynomial K) (p : ℕ) [CharP K p] (hp : p.Prime) :
    ℕ × (Polynomial K → ℝ) := by
  classical
  exact if hP : P.Monic ∧ Irreducible P then
    letI : Fact P.Monic := ⟨hP.1⟩
    letI : Fact (Irreducible P) := ⟨hP.2⟩
    oddPair K P (residueShiftRoot K P Q u W p hp) (residueShiftRoot K P B v W p hp)
      (localExponent K D Q P) (localExponent K E B P)
  else (0,fun _ => 1)

theorem restores_fiber_at (P Q B u v T W D E : Polynomial K) (p : ℕ) [CharP K p] (hp : p.Prime)
    (hP : P.Monic ∧ Irreducible P) (hT : T ≠ 0) :
    let R := oddFiberAt K P Q B u v W D E p hp
    Restores K (familyPunctureBudget K Q B T D E P * P.natDegree)
      (fun z => fiberLocalAt K P Q B u v T W D E z p hp) R.1 R.2 := by
  classical
  letI : Fact P.Monic := ⟨hP.1⟩
  letI : Fact (Irreducible P) := ⟨hP.2⟩
  simp only [oddFiberAt,fiberLocalAt,dif_pos hP]
  exact restores_local K P (residueShiftRoot K P Q u W p hp)
    (residueShiftRoot K P B v W p hp) (localExponent K D Q P) (localExponent K E B P) T hT

def longOddPart (p n j l : ℕ) [CharP K p] (hp : p.Prime) (T B Q r : Polynomial K) :
    ℕ × (Polynomial K → ℝ) :=
  let R := fun P => oddFiberAt K P Q B (longBasePoint K B Q T).1 (longBasePoint K B Q T).2
    (longRepresentative K (j-longSmallDegree n l) r)
    (longD1 K T B Q r) (longD2 K n l T B Q r) p hp
  let S := longPrimeSet K n l T B Q r
  (∑ P ∈ S, (R P).1, fun z => ∏ P ∈ S, (R P).2 z)

theorem restores_long (p n j l : ℕ) [CharP K p] (hp : p.Prime)
    (T B Q r : Polynomial K) (hT : T ≠ 0)
    (hD : longD1 K T B Q r ≠ 0) (hE : longD2 K n l T B Q r ≠ 0) :
    let R := longOddPart K p n j l hp T B Q r
    Restores K (longPunctureCount K n l T B Q r)
      (longFiberLocalWeight K p n j l hp T B Q r) R.1 R.2 := by
  classical
  simp only [longOddPart,longPunctureCount,if_neg (not_or.mpr ⟨hD,hE⟩)]
  unfold longFiberLocalWeight
  exact restores_prod K (longPrimeSet K n l T B Q r) _ _ _ _
    (fun P hP => restores_fiber_at K P Q B (longBasePoint K B Q T).1 (longBasePoint K B Q T).2
      T (longRepresentative K (j-longSmallDegree n l) r)
      (longD1 K T B Q r) (longD2 K n l T B Q r) p hp
      (longPrimeSet_good K n l T B Q r P hP) hT)

theorem long_complete_box (p n j l : ℕ) [CharP K p] (hp : p.Prime)
    (T B Q r : Polynomial K) (b : ℕ)
    (hb : (completeModulus K (longPrimeSet K n l T B Q r)).natDegree ≤ b) :
    lowMean K b (longFiberLocalWeight K p n j l hp T B Q r) =
      longCompleteCharacterMean K p n j l hp T B Q r := by
  classical
  let S := longPrimeSet K n l T B Q r
  have hs := longPrimeSet_good K n l T B Q r
  let m := completeModulus K S
  let F : AdjoinRoot m → ℝ := fun x => ∏ P : ↥S,
    longLocalResidueFunction K p n j l hp T B Q r P (completeCRT K S hs x P)
  unfold lowMean
  simp_rw [long_character_weight_CRT K p n j l hp T B Q r]
  exact residue_quotient_average K m (completeModulus_monic K S hs) b hb F

theorem period_oddFiberAt (P Q B u v W D E : Polynomial K) (p : ℕ) [CharP K p] (hp : p.Prime) :
    let R := oddFiberAt K P Q B u v W D E p hp
    BoundedPeriod K R.1 R.2 := by
  classical
  by_cases hP : P.Monic ∧ Irreducible P
  · letI : Fact P.Monic := ⟨hP.1⟩
    letI : Fact (Irreducible P) := ⟨hP.2⟩
    simp only [oddFiberAt,dif_pos hP]
    exact period_oddPair K P (residueShiftRoot K P Q u W p hp) (residueShiftRoot K P B v W p hp)
      (localExponent K D Q P) (localExponent K E B P)
  · simpa only [oddFiberAt,dif_neg hP] using period_one K

theorem period_longOddPart (p n j l : ℕ) [CharP K p] (hp : p.Prime) (T B Q r : Polynomial K) :
    let R := longOddPart K p n j l hp T B Q r
    BoundedPeriod K R.1 R.2 := by
  let R := fun P => oddFiberAt K P Q B (longBasePoint K B Q T).1 (longBasePoint K B Q T).2
    (longRepresentative K (j-longSmallDegree n l) r)
    (longD1 K T B Q r) (longD2 K n l T B Q r) p hp
  exact period_prod K (longPrimeSet K n l T B Q r) R
    (fun P _ => period_oddFiberAt K P Q B (longBasePoint K B Q T).1 (longBasePoint K B Q T).2
      (longRepresentative K (j-longSmallDegree n l) r)
      (longD1 K T B Q r) (longD2 K n l T B Q r) p hp)

/-- Only the interior range of the merged odd product needs an estimate. -/
theorem long_difference_of_odd_part (p n j l : ℕ) [CharP K p] (hp : p.Prime)
    (T B Q r : Polynomial K) (hT : T ≠ 0)
    (hD : longD1 K T B Q r ≠ 0) (hE : longD2 K n l T B Q r ≠ 0)
    (H : let R := longOddPart K p n j l hp T B Q r
         InteriorComparison K R.1 R.2)
    (ht : 0 < fiberDim p (j-longSmallDegree n l)) :
    |longRestrictedCharacterMean K p n j l hp T B Q r -
      longCompleteCharacterMean K p n j l hp T B Q r| ≤
      2 * binomialTail (longPunctureCount K n l T B Q r)
        (fiberDim p (j-longSmallDegree n l)) (1/Real.sqrt (fieldSize K)) := by
  let R := longOddPart K p n j l hp T B Q r
  let M := longPunctureCount K n l T B Q r
  let F := longFiberLocalWeight K p n j l hp T B Q r
  have hR : AffineComparison K R.1 R.2 :=
    affine_of_interior K R.1 R.2 (period_longOddPart K p n j l hp T B Q r) H
  have hF : AffineComparison K M F := by
    have h := restores_long K p n j l hp T B Q r hT hD hE 0 (fun _ => 1)
    simp only [zero_add,one_mul] at h
    exact h hR
  let d := (completeModulus K (longPrimeSet K n l T B Q r)).natDegree
  let b := max d M
  have he := hF.2 0 1 _ b ht (le_max_right d M)
  simp only [one_mul,zero_add] at he
  rw [← long_complete_box K p n j l hp T B Q r b (le_max_left d M)]
  exact he

/-- Unconditional (6) with arbitrary gates and even exponents whenever
the odd roots after merging have total geometric degree at most two. -/
theorem long_difference_small_odd (p n j l : ℕ) [CharP K p] (hp : p.Prime)
    (T B Q r : Polynomial K) (hT : T ≠ 0)
    (hD : longD1 K T B Q r ≠ 0) (hE : longD2 K n l T B Q r ≠ 0)
    (hr : (longOddPart K p n j l hp T B Q r).1 ≤ 2)
    (ht : 0 < fiberDim p (j-longSmallDegree n l)) :
    |longRestrictedCharacterMean K p n j l hp T B Q r -
      longCompleteCharacterMean K p n j l hp T B Q r| ≤
      2 * binomialTail (longPunctureCount K n l T B Q r)
        (fiberDim p (j-longSmallDegree n l)) (1/Real.sqrt (fieldSize K)) := by
  refine long_difference_of_odd_part K p n j l hp T B Q r hT hD hE ?_ ht
  change InteriorComparison K (longOddPart K p n j l hp T B Q r).1 (longOddPart K p n j l hp T B Q r).2
  intro A B t ht1 htm
  omega

#print axioms tail_nonnegative
#print axioms tail_pascal
#print axioms tail_mono_budget
#print axioms tail_at_zero
#print axioms tail_block
#print axioms auxiliary_cross
#print axioms auxiliary_cross_ne_zero
#print axioms auxiliary_common_dvd
#print axioms derivative_probe
#print axioms derivative_divisor_count
#print axioms lowMean_abs
#print axioms residue_degree_iff
#print axioms residue_inclusion
#print axioms residue_mul_iff
#print axioms slice_mean
#print axioms slice_small
#print axioms affine_comparison_mono
#print axioms affine_comparison_one
#print axioms affine_slice_difference
#print axioms affine_delete_class
#print axioms affine_delete
#print axioms restores_mul
#print axioms restores_prod
#print axioms restores_gate
#print axioms restores_power
#print axioms restores_pair
#print axioms restores_local
#print axioms period_one
#print axioms period_mul
#print axioms period_prod
#print axioms mean_periodic
#print axioms affine_of_interior
#print axioms period_rootPower
#print axioms period_oddPair
#print axioms restores_fiber_at
#print axioms restores_long
#print axioms long_complete_box
#print axioms period_oddFiberAt
#print axioms period_longOddPart
#print axioms long_difference_of_odd_part
#print axioms long_difference_small_odd
end
end TwinGoldFqt
