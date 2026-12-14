import TwinGoldFqt.GoldbachTransport
import TwinGoldFqt.ShortTail

/-! The short-divisor part of the slope-minus-one Goldbach correlation.
The existing uniform progression hypothesis can be reused for every
coprime residue of the full target. No long-divisor estimate is assumed
or proved here. -/
namespace TwinGoldFqt
noncomputable section
variable (K : Type*) [Field K] [Fintype K]

theorem goldbach_target_properties (n : ℕ) (h : Polynomial K)
    (hh : h ∈ residues K n) (h2 : (2 : K) ≠ 0) :
    goldbachTarget K n h ≠ 0 ∧ (goldbachTarget K n h).natDegree ≤ n := by
  have hhn := (mem_residues_iff K n h).mp hh n le_rfl
  have hc : (goldbachTarget K n h).coeff n = (2 : K) := by
    simp [goldbachTarget,Polynomial.coeff_add,Polynomial.coeff_X_pow,hhn,one_add_one_eq_two]
  constructor
  · intro hz
    apply h2
    simpa [hz] using hc.symm
  · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro m hm
    have hhm := (mem_residues_iff K n h).mp hh m (le_of_lt hm)
    simp [goldbachTarget,Polynomial.coeff_add,Polynomial.coeff_X_pow,ne_of_lt hm,ne_of_gt hm,hhm]

def goldbachShortInner (n j : ℕ) (h C : Polynomial K) : ℝ :=
  (coprimeMonics K (n-j) (goldbachTarget K n h)).sum
    (fun B => vonMangoldt K (goldbachTarget K n h-C*B))

def goldbachShortPart (n : ℕ) (h : Polynomial K) : ℝ :=
  (Finset.range (cutoff n+1)).sum (fun j => goldbachDivisorTerm K n j h)

/-- The omitted non-coprime B terms map injectively to monic degree-n
polynomials having nontrivial common factors with the full target. -/
theorem goldbach_dropped_weight_bound (n j : ℕ) (h C : Polynomial K)
    (hn : 0 < n) (hh : h ∈ residues K n) (h2 : (2 : K) ≠ 0)
    (hc : C ∈ monics K j) (hj : j ≤ n) :
    |goldbachShortInner K n j h C-progression K n C (goldbachTarget K n h)| ≤ (n : ℝ) := by
  classical
  let T := goldbachTarget K n h
  let D := (monics K (n-j)).filter (fun B => ¬ IsCoprime B T)
  let u : Polynomial K → ℝ := fun B => vonMangoldt K (T-C*B)
  let F : Polynomial K → Polynomial K := fun B => T-C*B
  have hm := ((mem_monics_iff K j C).mp hc).1
  have hT := goldbach_target_properties K n h hh h2
  have hsum := Finset.sum_filter_add_sum_filter_not (monics K (n-j))
    (fun B => IsCoprime B T) u
  change goldbachShortInner K n j h C+D.sum u = _ at hsum
  have hprog := goldbach_progression_reindex K n j C h hc hj hh
  change (monics K (n-j)).sum u = _ at hprog
  rw [hprog] at hsum
  have hpos : 0 ≤ D.sum u := Finset.sum_nonneg (fun B _ => vonMangoldt_nonneg K _)
  have hsub : D.image F ⊆ omittedMonics K n T := by
    intro f hf
    obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hf
    have hB' := Finset.mem_filter.mp hB
    have hmon := monic_mul_mem K j (n-j) C B hc hB'.1
    rw [Nat.add_sub_of_le hj] at hmon
    apply Finset.mem_filter.mpr
    refine ⟨goldbach_partner_monic K n h (C*B) hh hmon,?_⟩
    intro hcop
    have hd : T ∣ F B-(-(C*B)) := ⟨1,by dsimp [F]; ring⟩
    have hcb := (coprime_congr K (F B) (-(C*B)) T hd).mp hcop
    have hcb' : IsCoprime (C*B) T := by
      obtain ⟨a,b,hab⟩ := hcb
      exact ⟨-a,b,by simpa only [mul_neg,neg_mul] using hab⟩
    exact hB'.2 hcb'.of_mul_left_right
  have hle : D.sum u ≤ (n : ℝ) := by
    calc
      _ = (D.image F).sum (vonMangoldt K) := by
        rw [Finset.sum_image]
        intro a _ b _ he
        apply mul_left_cancel₀ hm.ne_zero
        dsimp [F] at he
        linear_combination -he
      _ ≤ (omittedMonics K n T).sum (vonMangoldt K) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => vonMangoldt_nonneg K _)
      _ ≤ (T.natDegree : ℝ) := omitted_weight_le_degree K n T hn hT.1
      _ ≤ _ := by exact_mod_cast hT.2
  have he : goldbachShortInner K n j h C-progression K n C T = -D.sum u := by linarith
  rw [he,abs_neg,abs_of_nonneg hpos]
  exact hle

theorem goldbach_short_weighted_inner_bound (delta A : ℝ)
    (hA : 0 ≤ A)
    (hprog : ∀ n g a, g.Monic → Squarefree g → 1 ≤ g.natDegree →
      g.natDegree ≤ cutoff n → IsCoprime a g →
      |progression K n g a - fieldSize K^n/totient K g| ≤
        A*qpow (fieldSize K) ((1-delta)*((n-g.natDegree : ℕ) : ℝ)))
    (n j : ℕ) (h C : Polynomial K) (hn : 0 < n) (hh : h ∈ residues K n)
    (h2 : (2 : K) ≠ 0)
    (hC : C ∈ coprimeMonics K j (goldbachTarget K n h)) (hj1 : 1 ≤ j) (hj : j ≤ cutoff n) :
    |mobius K C*(goldbachShortInner K n j h C-fieldSize K^n/totient K C)| ≤
      A*qpow (fieldSize K) ((1-delta)*((n-j : ℕ) : ℝ))+(n : ℝ) := by
  classical
  have hq : 0 < fieldSize K := lt_trans zero_lt_one (fieldSize_gt_one K)
  by_cases hz : mobius K C = 0
  · rw [hz,zero_mul,abs_zero]
    exact add_nonneg (mul_nonneg hA (qpow_nonneg _ _ hq.le)) (by positivity)
  · obtain ⟨hCm,hCc⟩ := Finset.mem_filter.mp hC
    obtain ⟨hm,hd⟩ := (mem_monics_iff K j C).mp hCm
    have hs := mobius_nonzero_squarefree K C hz
    have hj' : j ≤ n := by unfold cutoff at hj; omega
    have hpr := hprog n C (goldbachTarget K n h) hm hs (by rw [hd]; exact hj1)
      (by rw [hd]; exact hj) hCc.symm
    rw [hd] at hpr
    have hdrop := goldbach_dropped_weight_bound K n j h C hn hh h2 hCm hj'
    have hdiff : |goldbachShortInner K n j h C-fieldSize K^n/totient K C| ≤
        A*qpow (fieldSize K) ((1-delta)*((n-j : ℕ) : ℝ))+(n : ℝ) := by
      calc
        _ = |(goldbachShortInner K n j h C-progression K n C (goldbachTarget K n h))+
            (progression K n C (goldbachTarget K n h)-fieldSize K^n/totient K C)| := by congr 1; ring
        _ ≤ _ := (abs_add_le _ _).trans (by linarith only [hdrop,hpr])
    rw [abs_mul]
    calc
      _ ≤ 1*|goldbachShortInner K n j h C-fieldSize K^n/totient K C| :=
        mul_le_mul_of_nonneg_right (mobius_abs_le_one K C) (abs_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact hdiff

theorem goldbach_short_uniform_of_progression (delta : ℝ) (hd : 0 < delta)
    (hd' : delta ≤ 1/4) (H : ShortProgression K delta) (h2 : (2 : K) ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n h, 0 < n → h ∈ residues K n →
      |goldbachShortPart K n h-shortMain K n (goldbachTarget K n h)| ≤ C * rate K (delta/6) n := by
  classical
  obtain ⟨A,hA,hprog⟩ := H
  let q := fieldSize K
  have hq := fieldSize_gt_one K
  have hq0 : 0 < q := by dsimp [q]; linarith
  obtain ⟨L,hL,habsorb⟩ := polynomial_absorption q (delta/6) (delta/3) hq
    (by linarith) 3
  refine ⟨2*(A+1)*L,by positivity,?_⟩
  intro n h hn hh
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  let R := qpow q ((1-delta/3)*(n : ℝ))
  have hR : 0 ≤ R := qpow_nonneg _ _ hq0.le
  let e : ℕ → ℝ := fun j => -(j : ℝ)*((coprimeMonics K j (goldbachTarget K n h)).sum
    (fun C => mobius K C*(goldbachShortInner K n j h C-q^n/totient K C)))
  have hsum : goldbachShortPart K n h-shortMain K n (goldbachTarget K n h) =
      (Finset.range (cutoff n+1)).sum e := by
    unfold goldbachShortPart shortMain
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    unfold goldbachDivisorTerm e goldbachShortInner
    dsimp [q]
    rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro C _
    ring
  have hbound : ∀ j ∈ Finset.range (cutoff n+1), |e j| ≤ (n : ℝ)*(A+(n : ℝ))*R := by
    intro j hj
    have hj' : j ≤ cutoff n := by have := Finset.mem_range.mp hj; omega
    have hjn : j ≤ n := by unfold cutoff at hj'; omega
    by_cases hj0 : j = 0
    · simp only [e,hj0,Nat.cast_zero,neg_zero,zero_mul,abs_zero]
      exact mul_nonneg (mul_nonneg (by positivity) (by positivity)) hR
    · have hcount : ((coprimeMonics K j (goldbachTarget K n h)).card : ℝ) ≤ q^j := by
        have hc : (coprimeMonics K j (goldbachTarget K n h)).card ≤ (monics K j).card :=
          Finset.card_filter_le _ _
        rw [monics_card] at hc
        dsimp [q,fieldSize]
        exact_mod_cast hc
      obtain ⟨hbudget1,hbudget2⟩ := short_exponent_budget q delta hq hd hd' n j hj'
      let B := A*qpow q ((1-delta)*((n-j : ℕ) : ℝ))+(n : ℝ)
      have hB : 0 ≤ B := add_nonneg (mul_nonneg hA (qpow_nonneg _ _ hq0.le)) (by positivity)
      have he1 : |(coprimeMonics K j (goldbachTarget K n h)).sum (fun C =>
          mobius K C*(goldbachShortInner K n j h C-q^n/totient K C))| ≤
          ((coprimeMonics K j (goldbachTarget K n h)).card : ℝ)*B := by
        calc
          _ ≤ (coprimeMonics K j (goldbachTarget K n h)).sum (fun C => |mobius K C*(goldbachShortInner K n j h C-q^n/totient K C)|) := by
            simpa only [Real.norm_eq_abs] using norm_sum_le (coprimeMonics K j (goldbachTarget K n h))
              (fun C => mobius K C*(goldbachShortInner K n j h C-q^n/totient K C))
          _ ≤ (coprimeMonics K j (goldbachTarget K n h)).sum (fun _ => B) :=
            Finset.sum_le_sum (fun C hC => goldbach_short_weighted_inner_bound K delta A hA hprog n j h C hn hh h2 hC
              (by omega) hj')
          _ = _ := by simp [nsmul_eq_mul]
      have he2 : q^j*B ≤ (A+(n : ℝ))*R := by
        dsimp [B,R]
        calc
          _ = A*(q^j*qpow q ((1-delta)*((n-j : ℕ) : ℝ)))+(n : ℝ)*q^j := by ring
          _ ≤ A*qpow q ((1-delta/3)*(n : ℝ))+(n : ℝ)*qpow q ((1-delta/3)*(n : ℝ)) :=
            add_le_add (mul_le_mul_of_nonneg_left hbudget1 hA)
              (mul_le_mul_of_nonneg_left hbudget2 (by positivity))
          _ = _ := by ring
      unfold e
      rw [abs_mul,abs_neg,abs_of_nonneg (show 0 ≤ (j : ℝ) by positivity)]
      have hjr : (j : ℝ) ≤ n := by exact_mod_cast hjn
      calc
        _ ≤ (j : ℝ)*(((coprimeMonics K j (goldbachTarget K n h)).card : ℝ)*B) :=
          mul_le_mul_of_nonneg_left he1 (by positivity)
        _ ≤ (j : ℝ)*(q^j*B) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcount hB) (by positivity)
        _ ≤ (j : ℝ)*((A+(n : ℝ))*R) := mul_le_mul_of_nonneg_left he2 (by positivity)
        _ ≤ _ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right hjr (mul_nonneg (by positivity) hR)
  change |goldbachShortPart K n h-shortMain K n (goldbachTarget K n h)| ≤ _
  rw [hsum]
  have hcut : cutoff n ≤ n := by unfold cutoff; omega
  have hcutr : ((cutoff n : ℕ) : ℝ)+1 ≤ 2*(n : ℝ) := by
    have hc : (cutoff n : ℝ) ≤ n := by exact_mod_cast hcut
    linarith
  have hAn : A+(n : ℝ) ≤ (A+1)*(n : ℝ) := by nlinarith only [hA,hnr]
  calc
    _ ≤ (Finset.range (cutoff n+1)).sum (fun j => |e j|) := by
      simpa only [Real.norm_eq_abs] using norm_sum_le (Finset.range (cutoff n+1)) e
    _ ≤ (Finset.range (cutoff n+1)).sum (fun _ => (n : ℝ)*(A+(n : ℝ))*R) := Finset.sum_le_sum hbound
    _ = ((cutoff n : ℝ)+1)*((n : ℝ)*(A+(n : ℝ))*R) := by simp [nsmul_eq_mul,Nat.cast_add]
    _ ≤ (2*(n : ℝ))*((n : ℝ)*((A+1)*(n : ℝ))*R) :=
      mul_le_mul hcutr
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAn (by positivity)) hR)
        (by positivity) (by positivity)
    _ = 2*(A+1)*((n : ℝ)^3*R) := by ring
    _ ≤ 2*(A+1)*(L*rate K (delta/6) n) :=
      mul_le_mul_of_nonneg_left (habsorb n) (by positivity)
    _ = _ := by ring

#print axioms goldbach_target_properties
#print axioms goldbach_dropped_weight_bound
#print axioms goldbach_short_weighted_inner_bound
#print axioms goldbach_short_uniform_of_progression
end
end TwinGoldFqt
