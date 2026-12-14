import TwinGoldFqt.BinomialTail
import TwinGoldFqt.TraceInterfaces

/-!
Section 5, pp. 5–6: conditional analytic assembly of Proposition 2.
The character comparison, arithmetic reindexing and the count of
derivatives at fixed squarefree part are supplied as explicit inputs.
We prove the conductor ratio, exact decay exponent, degree-bin
summation, both exponent savings, and the final n^4 summation.
-/
namespace TwinGoldFqt

noncomputable section

def qpow (q x : ℝ) : ℝ := Real.rpow q x

theorem qpow_add (q x y : ℝ) (hq : 0 < q) :
    qpow q (x + y) = qpow q x * qpow q y :=
  Real.rpow_add hq x y

theorem qpow_nat (q : ℝ) (n : ℕ) : qpow q (n : ℝ) = q ^ n :=
  Real.rpow_natCast q n

theorem qpow_mono (q : ℝ) (hq : 1 ≤ q) {x y : ℝ} (h : x ≤ y) :
    qpow q x ≤ qpow q y :=
  Real.rpow_le_rpow_of_exponent_le hq h

theorem qpow_nonneg (q x : ℝ) (hq : 0 ≤ q) : 0 ≤ qpow q x :=
  Real.rpow_nonneg hq x

def longEps (q : ℝ) (p : ℕ) : ℝ := 2 * paperDelta q (paperBase p)

def longSaving (q : ℝ) (p : ℕ) : ℝ :=
  min (1 / 3200) (longEps q p / (200 * (p : ℝ)))

def tailConstant (q : ℝ) (p : ℕ) : ℝ :=
  2 / ((1 / Real.sqrt q) * (600 * (p : ℝ)))

theorem long_threshold (q : ℝ) (p : ℕ) (hp : 3 ≤ p)
    (hq : paperBase p ^ 2 < q) :
    1 < q ∧ 0 < longEps q p ∧ 0 < longSaving q p := by
  obtain ⟨hq1, hd, _, _⟩ := paper_delta_properties q (paperBase p) (paper_base_large p hp) hq
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have he : 0 < longEps q p := by unfold longEps; linarith
  refine ⟨hq1, he, ?_⟩
  unfold longSaving
  exact lt_min (by norm_num) (div_pos he (by positivity))

/-- The precise epsilon of p. 6 is twice the short-divisor delta. -/
theorem long_decay_identity (q : ℝ) (p : ℕ) (hp : 3 ≤ p)
    (hq : paperBase p ^ 2 < q) :
    qpow q (-longEps q p) = Real.exp 1 * (1 / Real.sqrt q) * (600 * (p : ℝ)) := by
  obtain ⟨hq1, _, _, hid⟩ := paper_delta_properties q (paperBase p)
    (paper_base_large p hp) hq
  have hq0 : 0 < q := by linarith
  have hB0 : 0 < paperBase p := lt_of_lt_of_le (by norm_num) (paper_base_large p hp)
  have hs : 0 < Real.sqrt q := Real.sqrt_pos.2 hq0
  calc
    _ = Real.exp (Real.log q * (-longEps q p)) := Real.rpow_def_of_pos hq0 _
    _ = Real.exp (Real.log (paperBase p / Real.sqrt q)) := by
      congr 1
      rw [Real.log_div hB0.ne' hs.ne', Real.log_sqrt hq0.le]
      unfold longEps
      linarith only [hid]
    _ = paperBase p / Real.sqrt q := Real.exp_log (div_pos hB0 hs)
    _ = _ := by unfold paperBase; ring

theorem conductor_ratio (n d t M p : ℕ)
    (hd : n < 200 * d) (ht : d ≤ p * t) (hM : M ≤ 3 * n) :
    (M : ℝ) ≤ (600 * (p : ℝ)) * (t : ℝ) := by
  have hd' : (n : ℝ) < 200 * (d : ℝ) := by exact_mod_cast hd
  have ht' : (d : ℝ) ≤ (p : ℝ) * (t : ℝ) := by exact_mod_cast ht
  have hM' : (M : ℝ) ≤ 3 * (n : ℝ) := by exact_mod_cast hM
  linarith

/-- One normalized fiber: conditional on the two cohomological
trace arrays and a bound on the absolute product of local means. -/
theorem fiber_local_bound (q : ℝ) (p M t nu : ℕ) (hp : 3 ≤ p)
    (hq : paperBase p ^ 2 < q) (ht : 1 ≤ t)
    (hM : (M : ℝ) ≤ (600 * (p : ℝ)) * (t : ℝ))
    (a b : ℕ → ℝ)
    (hmatch : ∀ i ∈ Finset.range (M + 1), i < t - 1 → a i = b i)
    (ha : ∀ i ∈ Finset.range (M + 1), |a i| ≤
      (M.choose i : ℝ) * (1 / Real.sqrt q) ^ i)
    (hb : ∀ i ∈ Finset.range (M + 1), |b i| ≤
      (M.choose i : ℝ) * (1 / Real.sqrt q) ^ i)
    (hmean : |(Finset.range (M + 1)).sum b| ≤ qpow q (-(nu : ℝ))) :
    |(Finset.range (M + 1)).sum a| ≤
      qpow q (-(nu : ℝ)) + tailConstant q p * qpow q (-longEps q p * (t : ℝ)) := by
  obtain ⟨hq1, he, _⟩ := long_threshold q p hp hq
  have hq0 : 0 < q := by linarith
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  let x : ℝ := 1 / Real.sqrt q
  let R : ℝ := 600 * (p : ℝ)
  have hx : 0 < x := by dsimp [x]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  have hid : qpow q (-longEps q p) = Real.exp 1 * x * R :=
    long_decay_identity q p hp hq
  have hsmall : x * R ≤ 1 := by
    have h1 : qpow q (-longEps q p) ≤ 1 := by
      calc
        _ ≤ qpow q 0 := qpow_mono q hq1.le (by linarith)
        _ = 1 := Real.rpow_zero q
    have h2 : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
    have h3 := mul_le_mul_of_nonneg_right h2 (mul_nonneg hx.le hR.le)
    rw [hid] at h1
    nlinarith only [h1, h3]
  have hpow : qpow q (-longEps q p * (t : ℝ)) =
      (Real.exp 1 * x * R) ^ t := by
    calc
      _ = (qpow q (-longEps q p)) ^ t := Real.rpow_mul_natCast hq0.le _ _
      _ = _ := by rw [hid]
  have htail := lemma_three_tail M t a b x R hx hR ht hsmall hM hmatch ha hb
  have htail' : |(Finset.range (M + 1)).sum a - (Finset.range (M + 1)).sum b| ≤
      tailConstant q p * qpow q (-longEps q p * (t : ℝ)) := by
    rw [hpow]
    change _ ≤ 2 / (x * R) * (Real.exp 1 * x * R) ^ t
    convert htail using 1 <;> ring
  calc
    _ = |((Finset.range (M + 1)).sum a - (Finset.range (M + 1)).sum b) +
         (Finset.range (M + 1)).sum b| := by congr 1 <;> ring
    _ ≤ _ := (abs_add_le _ _).trans (by linarith only [htail', hmean])

/-- Degree bins remove the factor q^nu from the count at degree nu.
This bound is finite, with no asymptotic notation in its hypotheses. -/
theorem degree_bin_mass {ι : Type*} (s : Finset ι) (deg : ι → ℕ)
    (N : ℕ) (q A r : ℝ) (hq : 0 < q) (hA : 0 ≤ A)
    (hdeg : ∀ i ∈ s, deg i ≤ N)
    (hcount : ∀ k ≤ N, ((s.filter (fun i => deg i = k)).card : ℝ) ≤
      A * qpow q (r + (k : ℝ))) :
    s.sum (fun i => qpow q (-(deg i : ℝ))) ≤
      ((N : ℝ) + 1) * A * qpow q r := by
  classical
  have hsplit : (Finset.range (N + 1)).sum (fun k =>
      (s.filter (fun i => deg i = k)).sum (fun _ => qpow q (-(k : ℝ)))) =
      s.sum (fun i => qpow q (-(deg i : ℝ))) := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_eq_single (deg i)]
    · simp
    · intro k hk hne
      simp [Ne.symm hne]
    · intro hnot
      exact (hnot (Finset.mem_range.mpr (by have := hdeg i hi; omega))).elim
  rw [← hsplit]
  calc
    _ ≤ (Finset.range (N + 1)).sum (fun _ => A * qpow q r) := by
      apply Finset.sum_le_sum
      intro k hk
      have hk' : k ≤ N := by have := Finset.mem_range.mp hk; omega
      calc
        _ = ((s.filter (fun i => deg i = k)).card : ℝ) * qpow q (-(k : ℝ)) := by
          simp [nsmul_eq_mul]
        _ ≤ (A * qpow q (r + (k : ℝ))) * qpow q (-(k : ℝ)) :=
          mul_le_mul_of_nonneg_right (hcount k hk') (qpow_nonneg q _ hq.le)
        _ = A * qpow q r := by
          rw [mul_assoc, ← qpow_add q _ _ hq]
          congr 1
          ring
    _ = _ := by simp [nsmul_eq_mul, Nat.cast_add, mul_assoc]

/-- The finite degree-bin count, with a uniform small exponential
allowance, implies the paper's q^(d/2+o(n)) mass estimate at the
explicit slack needed for the final rate. -/
theorem mass_envelope (q : ℝ) (hq : 1 < q) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ n : ℕ,
      (2 * (n : ℝ) + 1) ≤ L * qpow q ((n : ℝ) / 4800) := by
  have hq0 : 0 < q := by linarith
  obtain ⟨A, hA, ha⟩ := polynomial_absorption q (1 - 1 / 4800) 1 hq (by norm_num) 1
  refine ⟨2 * A + 1, by positivity, ?_⟩
  intro n
  have hn := ha n
  have he : (1 - (1 - 1 / 4800 : ℝ)) * (n : ℝ) = (n : ℝ) / 4800 := by ring
  rw [he] at hn
  have hn' : (n : ℝ) ≤ A * qpow q ((n : ℝ) / 4800) := by
    simpa [qpow] using hn
  have h1 : 1 ≤ qpow q ((n : ℝ) / 4800) := Real.one_le_rpow hq.le (by positivity)
  linarith only [hn', h1]

theorem long_exponent_savings (q : ℝ) (p : ℕ) (n d t : ℝ)
    (hp : 3 ≤ p) (hq : paperBase p ^ 2 < q)
    (hn : 0 ≤ n) (hd : n / 200 < d)
    (htl : d ≤ (p : ℝ) * t) (htu : t ≤ d / 3 + 1) :
    d / 2 + t + n / 2400 ≤ d - longSaving q p * n + 1 ∧
    d - longEps q p * t ≤ d - longSaving q p * n := by
  obtain ⟨_, he, _⟩ := long_threshold q p hp hq
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hc1 : longSaving q p ≤ 1 / 3200 := min_le_left _ _
  have hc2 : longSaving q p ≤ longEps q p / (200 * (p : ℝ)) := min_le_right _ _
  have h1 := mul_le_mul_of_nonneg_right hc1 hn
  have ht : n / (200 * (p : ℝ)) ≤ t := by
    apply (div_le_iff₀ (by positivity : 0 < 200 * (p : ℝ))).2
    linarith only [hd, htl]
  have h2 := mul_le_mul_of_nonneg_left ht he.le
  have h3 := mul_le_mul_of_nonneg_right hc2 hn
  have h4 : longEps q p / (200 * (p : ℝ)) * n =
      longEps q p * (n / (200 * (p : ℝ))) := by ring
  rw [h4] at h3
  constructor <;> linarith only [hd, htu, h1, h2, h3, hn]

/-- Unnormalize and sum the normalized derivative fibers. The
cardinality bound is independent of the squarefree-part mass bound. -/
theorem unnormalize_fibers {ι : Type*} (s : Finset ι) (deg : ι → ℕ)
    (u : ι → ℝ) (q eps C : ℝ) (d t : ℕ) (hq : 0 < q) (hC : 0 ≤ C)
    (ht : t ≤ d) (hcard : (s.card : ℝ) ≤ q ^ (d - t))
    (hu : ∀ i ∈ s, |u i| ≤ qpow q (-(deg i : ℝ)) +
      C * qpow q (-eps * (t : ℝ))) :
    |q ^ t * s.sum u| ≤ q ^ t * s.sum (fun i => qpow q (-(deg i : ℝ))) +
      C * qpow q ((d : ℝ) - eps * (t : ℝ)) := by
  have hs : |s.sum u| ≤ s.sum (fun i => qpow q (-(deg i : ℝ))) +
      (s.card : ℝ) * (C * qpow q (-eps * (t : ℝ))) := by
    calc
      _ ≤ s.sum (fun i => |u i|) := by simpa only [Real.norm_eq_abs] using norm_sum_le s u
      _ ≤ s.sum (fun i => qpow q (-(deg i : ℝ)) + C * qpow q (-eps * (t : ℝ))) :=
        Finset.sum_le_sum hu
      _ = _ := by rw [Finset.sum_add_distrib]; simp [nsmul_eq_mul]
  have he : q ^ t * q ^ (d - t) = q ^ d := by
    rw [← pow_add, show t + (d - t) = d by omega]
  have hpow : q ^ d * qpow q (-eps * (t : ℝ)) =
      qpow q ((d : ℝ) - eps * (t : ℝ)) := by
    rw [← qpow_nat q d, ← qpow_add q _ _ hq]
    congr 1
    ring
  rw [abs_mul, abs_of_nonneg (pow_nonneg hq.le _)]
  calc
    _ ≤ q ^ t * (s.sum (fun i => qpow q (-(deg i : ℝ))) +
        (s.card : ℝ) * (C * qpow q (-eps * (t : ℝ)))) :=
      mul_le_mul_of_nonneg_left hs (pow_nonneg hq.le _)
    _ ≤ q ^ t * (s.sum (fun i => qpow q (-(deg i : ℝ))) +
        q ^ (d - t) * (C * qpow q (-eps * (t : ℝ)))) :=
      mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_right hcard
        (mul_nonneg hC (qpow_nonneg q _ hq.le))) _) (pow_nonneg hq.le _)
    _ = _ := by
      calc
        _ = q ^ t * s.sum (fun i => qpow q (-(deg i : ℝ))) +
            C * ((q ^ t * q ^ (d - t)) * qpow q (-eps * (t : ℝ))) := by ring
        _ = _ := by rw [he, hpow]

/-- A finite certificate for a single W-sum at fixed B,Q.
The fields describe the arithmetic/cohomological obligations rather
than assume the final W-sum bound. The degree count is the aggregate
per-degree consequence of the fixed-A congruence count on p. 6.
-/
structure LongFiberPacket where
  t : ℕ
  count : ℕ
  degreeA : Fin count → ℕ
  conductor : Fin count → ℕ
  traceA : Fin count → ℕ → ℝ
  traceB : Fin count → ℕ → ℝ

def LongFiberPacket.normalized (F : LongFiberPacket) (i : Fin F.count) : ℝ :=
  (Finset.range (F.conductor i + 1)).sum (F.traceA i)

def LongFiberPacket.value (F : LongFiberPacket) (q : ℝ) : ℝ :=
  q ^ F.t * ∑ i : Fin F.count, F.normalized i

structure LongFiberValid (q : ℝ) (p n d : ℕ) (A : ℝ) (F : LongFiberPacket) : Prop where
  tpos : 1 ≤ F.t
  tupper : F.t ≤ d
  tlower : d ≤ p * F.t
  tceil : (F.t : ℝ) ≤ (d : ℝ) / 3 + 1
  fiberCount : (F.count : ℝ) ≤ q ^ (d - F.t)
  degreeBound : ∀ i, F.degreeA i ≤ 2 * n
  conductorBound : ∀ i, F.conductor i ≤ 3 * n
  traceMatch : ∀ i j, j ∈ Finset.range (F.conductor i + 1) →
    j < F.t - 1 → F.traceA i j = F.traceB i j
  weightA : ∀ i j, j ∈ Finset.range (F.conductor i + 1) →
    |F.traceA i j| ≤ (Nat.choose (F.conductor i) j : ℝ) * (1 / Real.sqrt q) ^ j
  weightB : ∀ i j, j ∈ Finset.range (F.conductor i + 1) →
    |F.traceB i j| ≤ (Nat.choose (F.conductor i) j : ℝ) * (1 / Real.sqrt q) ^ j
  localMean : ∀ i, |(Finset.range (F.conductor i + 1)).sum (F.traceB i)| ≤
    qpow q (-(F.degreeA i : ℝ))
  degreeCount : ∀ k ≤ 2 * n,
    (((Finset.univ : Finset (Fin F.count)).filter (fun i => F.degreeA i = k)).card : ℝ) ≤
      A * qpow q ((d : ℝ) / 2 + (n : ℝ) / 4800 + (k : ℝ))

theorem long_fiber_uniform (q : ℝ) (p : ℕ) (hp : 3 ≤ p)
    (hq : paperBase p ^ 2 < q) (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n d : ℕ) (F : LongFiberPacket),
      n < 200 * d → LongFiberValid q p n d A F →
      |F.value q| ≤ C * qpow q ((d : ℝ) - longSaving q p * (n : ℝ)) := by
  obtain ⟨hq1, _, _⟩ := long_threshold q p hp hq
  have hq0 : 0 < q := by linarith
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hC : 0 ≤ tailConstant q p := by unfold tailConstant; positivity
  obtain ⟨L, hL, hmass⟩ := mass_envelope q hq1
  refine ⟨L * A * q + tailConstant q p, by positivity, ?_⟩
  intro n d F hd H
  let s : Finset (Fin F.count) := Finset.univ
  let r : ℝ := (d : ℝ) / 2 + (n : ℝ) / 4800
  have hbin := degree_bin_mass s F.degreeA (2*n) q A r hq0 hA
    (fun i _ => H.degreeBound i) H.degreeCount
  have hbin' : s.sum (fun i => qpow q (-(F.degreeA i : ℝ))) ≤
      L * A * qpow q ((d : ℝ) / 2 + (n : ℝ) / 2400) := by
    calc
      _ ≤ (2 * (n : ℝ) + 1) * A * qpow q r := by
        simpa only [Nat.cast_mul, Nat.cast_ofNat] using hbin
      _ ≤ (L * qpow q ((n : ℝ) / 4800)) * A * qpow q r :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hmass n) hA)
          (qpow_nonneg q _ hq0.le)
      _ = _ := by
        calc
          _ = L * A * (qpow q ((n : ℝ) / 4800) * qpow q r) := by ring
          _ = _ := by rw [← qpow_add q _ _ hq0]; dsimp [r]; congr 1 <;> ring
  have hu : ∀ i ∈ s, |F.normalized i| ≤ qpow q (-(F.degreeA i : ℝ)) +
      tailConstant q p * qpow q (-longEps q p * (F.t : ℝ)) := by
    intro i _
    exact fiber_local_bound q p (F.conductor i) F.t (F.degreeA i) hp hq H.tpos
      (conductor_ratio n d F.t (F.conductor i) p hd H.tlower (H.conductorBound i))
      (F.traceA i) (F.traceB i) (H.traceMatch i) (H.weightA i) (H.weightB i) (H.localMean i)
  have hcard : (s.card : ℝ) ≤ q ^ (d - F.t) := by simpa [s] using H.fiberCount
  have hsum := unnormalize_fibers s F.degreeA F.normalized q (longEps q p)
    (tailConstant q p) d F.t hq0 hC H.tupper hcard hu
  have hd' : (n : ℝ) / 200 < (d : ℝ) := by
    have hh : (n : ℝ) < 200 * (d : ℝ) := by exact_mod_cast hd
    linarith
  have ht' : (d : ℝ) ≤ (p : ℝ) * (F.t : ℝ) := by exact_mod_cast H.tlower
  obtain ⟨hmain, herr⟩ := long_exponent_savings q p n d F.t hp hq (by positivity)
    hd' ht' H.tceil
  let z := (d : ℝ) - longSaving q p * (n : ℝ)
  change |q ^ F.t * s.sum F.normalized| ≤ (L * A * q + tailConstant q p) * qpow q z
  calc
    _ ≤ q ^ F.t * s.sum (fun i => qpow q (-(F.degreeA i : ℝ))) +
        tailConstant q p * qpow q ((d : ℝ) - longEps q p * (F.t : ℝ)) := hsum
    _ ≤ q ^ F.t * (L * A * qpow q ((d : ℝ) / 2 + (n : ℝ) / 2400)) +
        tailConstant q p * qpow q ((d : ℝ) - longEps q p * (F.t : ℝ)) :=
      add_le_add_left (mul_le_mul_of_nonneg_left hbin' (pow_nonneg hq0.le _)) _
    _ = L * A * qpow q ((d : ℝ) / 2 + (F.t : ℝ) + (n : ℝ) / 2400) +
        tailConstant q p * qpow q ((d : ℝ) - longEps q p * (F.t : ℝ)) := by
      rw [← qpow_nat q F.t]
      have hh : qpow q (F.t : ℝ) * qpow q ((d : ℝ) / 2 + (n : ℝ) / 2400) =
          qpow q ((d : ℝ) / 2 + (F.t : ℝ) + (n : ℝ) / 2400) := by
        rw [← qpow_add q _ _ hq0]; congr 1 <;> ring
      calc
        _ = L * A * (qpow q (F.t : ℝ) * qpow q ((d : ℝ) / 2 + (n : ℝ) / 2400)) +
            tailConstant q p * qpow q ((d : ℝ) - longEps q p * (F.t : ℝ)) := by ring
        _ = _ := by rw [hh]
    _ ≤ L * A * qpow q (z + 1) + tailConstant q p * qpow q z :=
      add_le_add (mul_le_mul_of_nonneg_left (qpow_mono q hq1.le hmain) (mul_nonneg hL hA))
        (mul_le_mul_of_nonneg_left (qpow_mono q hq1.le herr) hC)
    _ = _ := by
      have hqone : qpow q 1 = q := Real.rpow_one q
      rw [qpow_add q _ _ hq0, hqone]
      ring

/-- Group the two divisor-expansion cases by j,k and then by B,Q.
All coefficient signs may depend on the individual B,Q pair. -/
structure LongBlock where
  d : ℕ
  count : ℕ
  weight : Fin count → ℝ
  fibers : Fin count → LongFiberPacket

def LongBlock.value (B : LongBlock) (q : ℝ) : ℝ :=
  ∑ i : Fin B.count, B.weight i * (B.fibers i).value q

structure LongBlockValid (q : ℝ) (p n : ℕ) (A : ℝ) (B : LongBlock) : Prop where
  dlow : n < 200 * B.d
  dhigh : B.d ≤ n
  pairCount : (B.count : ℝ) ≤ q ^ (n - B.d)
  weightBound : ∀ i, |B.weight i| ≤ (n : ℝ) ^ 2
  valid : ∀ i, LongFiberValid q p n B.d A (B.fibers i)

theorem long_block_bound (q c C : ℝ) (n : ℕ) (B : LongBlock)
    (hq : 0 < q) (hC : 0 ≤ C) (hd : B.d ≤ n)
    (hcount : (B.count : ℝ) ≤ q ^ (n - B.d))
    (hw : ∀ i, |B.weight i| ≤ (n : ℝ) ^ 2)
    (hf : ∀ i, |(B.fibers i).value q| ≤ C * qpow q ((B.d : ℝ) - c * (n : ℝ))) :
    |B.value q| ≤ (n : ℝ) ^ 2 * C * qpow q ((1-c) * (n : ℝ)) := by
  let R := C * qpow q ((B.d : ℝ) - c * (n : ℝ))
  have hR : 0 ≤ R := mul_nonneg hC (qpow_nonneg q _ hq.le)
  unfold LongBlock.value
  calc
    _ ≤ ∑ i : Fin B.count, |B.weight i * (B.fibers i).value q| := by
      simpa only [Real.norm_eq_abs] using
        norm_sum_le (Finset.univ : Finset (Fin B.count)) (fun i => B.weight i * (B.fibers i).value q)
    _ ≤ ∑ _i : Fin B.count, (n : ℝ) ^ 2 * R := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul (hw i) (hf i) (abs_nonneg _) (by positivity)
    _ = (B.count : ℝ) * ((n : ℝ) ^ 2 * R) := by simp [nsmul_eq_mul]
    _ ≤ q ^ (n - B.d) * ((n : ℝ) ^ 2 * R) :=
      mul_le_mul_of_nonneg_right hcount (mul_nonneg (sq_nonneg _) hR)
    _ = _ := by
      dsimp [R]
      rw [← qpow_nat q (n - B.d)]
      have hh : qpow q ((n - B.d : ℕ) : ℝ) * qpow q ((B.d : ℝ) - c * (n : ℝ)) =
          qpow q ((1-c) * (n : ℝ)) := by
        rw [← qpow_add q _ _ hq, Nat.cast_sub hd]
        congr 1 <;> ring
      calc
        _ = (n : ℝ)^2 * C * (qpow q ((n - B.d : ℕ) : ℝ) *
          qpow q ((B.d : ℝ) - c * (n : ℝ))) := by ring
        _ = _ := by rw [hh]

variable (K : Type*) [Field K] [Fintype K]

/-- Page 4–6 outstanding inputs: exact divisor expansion, the
derivative-fiber reindexing, local trace/mean data and the degree-bin
count. The count constant must be uniform in n,h,j,k,B,Q.
-/
def LongExpansionInput (p : ℕ) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ n h, admissible K n h →
    ∃ (N : ℕ) (B : Fin N → LongBlock),
      N ≤ 2 * n ^ 2 ∧
      (∀ i, LongBlockValid (fieldSize K) p n A (B i)) ∧
      longPart K n h = ∑ i : Fin N, (B i).value (fieldSize K)

/-- Proposition 2, at the manuscript's explicit choice of c1,
conditional on the separately inspectable finite certificates. -/
theorem proposition_two_conditional (p : ℕ) [CharP K p]
    (hfield : FieldSizeHypothesis K p) (H : LongExpansionInput K p) :
    0 < longSaving (fieldSize K) p ∧
      LongDivisorEstimate K (longSaving (fieldSize K) p) := by
  let q := fieldSize K
  have hp2 := hfield.1.two_le
  have hp : 3 ≤ p := by
    obtain ⟨k, hk⟩ := hfield.2.1
    omega
  have hq : paperBase p ^ 2 < q := hfield.2.2
  obtain ⟨hq1, _, hc⟩ := long_threshold q p hp hq
  have hq0 : 0 < q := by linarith
  obtain ⟨A, hA, hdata⟩ := H
  obtain ⟨C, hC, hf⟩ := long_fiber_uniform q p hp hq A hA
  refine ⟨hc, 2 * C, by positivity, ?_⟩
  intro n h hh
  obtain ⟨N, B, hN, hb, he⟩ := hdata n h hh
  let R := (n : ℝ)^2 * C * qpow q ((1-longSaving q p) * (n : ℝ))
  have hR : 0 ≤ R := mul_nonneg (mul_nonneg (sq_nonneg _) hC) (qpow_nonneg q _ hq0.le)
  have hbound : ∀ i, |(B i).value q| ≤ R := by
    intro i
    have hv := hb i
    exact long_block_bound q (longSaving q p) C n (B i) hq0 hC hv.dhigh hv.pairCount
      hv.weightBound (fun j => hf n (B i).d ((B i).fibers j) hv.dlow (hv.valid j))
  rw [he]
  change |∑ i : Fin N, (B i).value q| ≤
    2 * C * (n : ℝ)^4 * qpow q ((1-longSaving q p) * (n : ℝ))
  have hN' : (N : ℝ) ≤ 2 * (n : ℝ)^2 := by exact_mod_cast hN
  calc
    _ ≤ ∑ i : Fin N, |(B i).value q| := by
      simpa only [Real.norm_eq_abs] using norm_sum_le (Finset.univ : Finset (Fin N))
        (fun i => (B i).value q)
    _ ≤ ∑ _i : Fin N, R := Finset.sum_le_sum (fun i _ => hbound i)
    _ = (N : ℝ) * R := by simp [nsmul_eq_mul]
    _ ≤ (2 * (n : ℝ)^2) * R := mul_le_mul_of_nonneg_right hN' hR
    _ = _ := by dsimp [R]; ring

#print axioms long_threshold
#print axioms long_decay_identity
#print axioms conductor_ratio
#print axioms fiber_local_bound
#print axioms degree_bin_mass
#print axioms mass_envelope
#print axioms long_exponent_savings
#print axioms unnormalize_fibers
#print axioms long_fiber_uniform
#print axioms long_block_bound
#print axioms proposition_two_conditional

end
end TwinGoldFqt
