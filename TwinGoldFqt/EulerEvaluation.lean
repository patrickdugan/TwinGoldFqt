import TwinGoldFqt.EulerBoxes
import TwinGoldFqt.FiberRealization

/-!
Complete the Euler input at q >= 4. Cofinal boxes exhaust monic
polynomials, their signed sums are exact finite Euler products,
and the absolute majorant controls the limiting operation.
Then Abel summation evaluates the weighted derivative at one.
-/
namespace TwinGoldFqt
noncomputable section
open Filter
open scoped Topology
variable (K : Type*) [Field K] [Fintype K]

theorem monicHWeight_at_one_summable (h : Polynomial K) (hh : h ≠ 0)
    (hq : 4 ≤ fieldSize K) :
    Summable (monicHWeight K h (fieldSize K)⁻¹) := by
  have hq0 : 0 < fieldSize K := by linarith
  apply Summable.of_norm
  simpa only [Real.norm_eq_abs] using monicHWeight_abs_summable K h hh
    (fieldSize K)⁻¹ (inv_nonneg.mpr hq0.le)
    (by rw [← one_div]; exact (div_le_iff₀ hq0).mpr (by linarith)) (by linarith)

theorem box_tendsto_singular_product (h : Polynomial K)
    (T : Finset (Polynomial K)) (hT : ∀ P ∈ T, P.Monic ∧ Irreducible P)
    (hq : 2 ≤ fieldSize K) :
    Tendsto (fun N : ℕ => (monicBox K T hT N).sum (monicHWeight K h (fieldSize K)⁻¹))
      atTop (𝓝 (∏ P ∈ T,singularFactor K h P)) := by
  simp_rw [monicBox_weight_sum]
  apply tendsto_finset_prod
  intro P hP
  exact (hPowerWeight_sum_at_one K h P (hT P hP).1 (hT P hP).2 hq).tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 1)

/-- The finite-product net over all polynomial indices converges
to the absolutely convergent sum over monic polynomials. The proof
uses cofinality of prime-exponent boxes, not a formal power series
identification or an assumed Euler product. -/
theorem monicHWeight_hasProd (h : Polynomial K) (hh : h ≠ 0)
    (hq : 4 ≤ fieldSize K) :
    HasProd (singularFactor K h) (∑' f : MonicPolynomial K, monicHWeight K h (fieldSize K)⁻¹ f) := by
  classical
  let w := monicHWeight K h (fieldSize K)⁻¹
  let L := ∑' f : MonicPolynomial K,w f
  have hsum : HasSum w L := (monicHWeight_at_one_summable K h hh hq).hasSum
  rw [HasSum,SummationFilter.unconditional,Metric.tendsto_atTop] at hsum
  change HasProd (singularFactor K h) L
  rw [HasProd,SummationFilter.unconditional,Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨S,hS⟩ := hsum (ε/2) (by linarith)
  let U := S.biUnion (fun f => primeDivisors K f.val)
  refine ⟨U,?_⟩
  intro V hV
  let T := V.filter (fun P => P.Monic ∧ Irreducible P)
  have hT : ∀ P ∈ T, P.Monic ∧ Irreducible P := fun P hP => (Finset.mem_filter.mp hP).2
  have hUT : U ⊆ T := by
    intro P hP
    obtain ⟨f,hf,hPf⟩ := Finset.mem_biUnion.mp hP
    have hp := primeDivisor_properties K f.val P hPf
    exact Finset.mem_filter.mpr ⟨hV hP, hp.1,hp.2.1⟩
  have hprod : (∏ P ∈ T,singularFactor K h P) =
      ∏ P ∈ V,singularFactor K h P := by
    apply Finset.prod_subset (Finset.filter_subset _ _)
    intro P hP hPT
    have hn : ¬ (P.Monic ∧ Irreducible P) := by
      intro hp
      exact hPT (Finset.mem_filter.mpr ⟨hP,hp⟩)
    simp [singularFactor,hn]
  let N₀ := S.sup (fun f : MonicPolynomial K => f.val.natDegree)
  have hsub : ∀ N ≥ N₀, S ⊆ monicBox K T hT N := by
    intro N hN f hf
    apply mem_monicBox_of_support K T hT N f
    · intro P hP
      exact hUT (Finset.mem_biUnion.mpr ⟨f,hf,hP⟩)
    · exact (Finset.le_sup hf).trans hN
  have hlim : Tendsto (fun N : ℕ => (monicBox K T hT N).sum w)
      atTop (𝓝 (∏ P ∈ V,singularFactor K h P)) := by
    rw [← hprod]
    exact box_tendsto_singular_product K h T hT (by linarith)
  have hevent : ∀ᶠ N : ℕ in atTop, dist ((monicBox K T hT N).sum w) L ≤ ε/2 := by
    filter_upwards [eventually_ge_atTop N₀] with N hN
    exact (hS _ (hsub N hN)).le
  have hdist := hlim.dist (tendsto_const_nhds (x := L))
  exact (le_of_tendsto hdist hevent).trans_lt (by linarith)

theorem monicHWeight_tsum_eq_singular (h : Polynomial K) (hh : h ≠ 0)
    (hq : 4 ≤ fieldSize K) :
    (∑' f : MonicPolynomial K,monicHWeight K h (fieldSize K)⁻¹ f) =
      singularSeries K h := by
  exact (monicHWeight_hasProd K h hh hq).tprod_eq.symm

/-- The actual monic subtype with a fixed degree. -/
def monicDegreeSet (j : ℕ) : Finset (MonicPolynomial K) := by
  classical
  exact (monics K j).attach.image (fun f =>
    ⟨f.val,((mem_monics_iff K j f.val).mp f.property).1⟩)

theorem mem_monicDegreeSet (j : ℕ) (f : MonicPolynomial K) :
    f ∈ monicDegreeSet K j ↔ f.val.natDegree = j := by
  classical
  unfold monicDegreeSet
  constructor
  · intro hf
    obtain ⟨g,_,he⟩ := Finset.mem_image.mp hf
    have hd := ((mem_monics_iff K j g.val).mp g.property).2
    have hg := congrArg Subtype.val he
    change g.val=f.val at hg
    rwa [hg] at hd
  · intro hf
    have hg : f.val ∈ monics K j := (mem_monics_iff K j f.val).mpr ⟨f.property,hf⟩
    exact Finset.mem_image.mpr ⟨⟨f.val,hg⟩,Finset.mem_attach _ _,Subtype.ext rfl⟩

theorem monicDegreeSet_weight (h : Polynomial K) (j : ℕ) :
    (monicDegreeSet K j).sum (monicHWeight K h (fieldSize K)⁻¹) =
      eulerHCoeff K h j := by
  classical
  unfold monicDegreeSet
  rw [Finset.sum_image]
  · have he : (∑ f ∈ (monics K j).attach,
        monicHWeight K h (fieldSize K)⁻¹
          ⟨f.val,((mem_monics_iff K j f.val).mp f.property).1⟩) =
        ∑ f ∈ (monics K j).attach,
          eulerHWeight K h f.val*((fieldSize K)⁻¹)^j := by
      apply Finset.sum_congr rfl
      intro f _
      change eulerHWeight K h f.val * (fieldSize K)⁻¹^f.val.natDegree =
        eulerHWeight K h f.val * (fieldSize K)⁻¹^j
      rw [((mem_monics_iff K j f.val).mp f.property).2]
    rw [he]
    calc
      _ = ∑ f ∈ monics K j, eulerHWeight K h f * (fieldSize K)⁻¹^j :=
        Finset.sum_attach (monics K j) (fun f : Polynomial K =>
          eulerHWeight K h f * (fieldSize K)⁻¹^j)
      _ = (fieldSize K^j * eulerHCoeff K h j) * (fieldSize K)⁻¹^j := by
        rw [← Finset.sum_mul,← eulerHCoeff_arithmetic K h j]
      _ = eulerHCoeff K h j := by
        have hq0 : fieldSize K ≠ 0 := by have := fieldSize_gt_one K; linarith
        calc
          _ = (fieldSize K * (fieldSize K)⁻¹)^j * eulerHCoeff K h j := by
            rw [mul_pow]
            ring
          _ = _ := by rw [mul_inv_cancel₀ hq0,one_pow,one_mul]
  · intro a _ b _ he
    exact Subtype.ext (congrArg (fun f : MonicPolynomial K => f.val) he)

def monicBelowSet (N : ℕ) : Finset (MonicPolynomial K) := by
  classical
  exact (Finset.range N).biUnion (monicDegreeSet K)

theorem monicBelowSet_weight (h : Polynomial K) (N : ℕ) :
    (monicBelowSet K N).sum (monicHWeight K h (fieldSize K)⁻¹) =
      ∑ j ∈ Finset.range N,eulerHCoeff K h j := by
  classical
  unfold monicBelowSet
  rw [Finset.sum_biUnion]
  · exact Finset.sum_congr rfl (fun j _ => monicDegreeSet_weight K h j)
  · intro j _ k _ hne
    apply Finset.disjoint_left.mpr
    intro f hj hk
    exact hne (((mem_monicDegreeSet K j f).mp hj).symm.trans
      ((mem_monicDegreeSet K k f).mp hk))

theorem monicBelowSet_cofinal :
    Tendsto (monicBelowSet K) atTop atTop := by
  classical
  apply tendsto_atTop.mpr
  intro S
  filter_upwards [eventually_ge_atTop (S.sup (fun f : MonicPolynomial K => f.val.natDegree)+1)] with N hN
  intro f hf
  have hdeg : f.val.natDegree ≤ S.sup (fun f : MonicPolynomial K => f.val.natDegree) :=
    Finset.le_sup (f := fun f : MonicPolynomial K => f.val.natDegree) hf
  exact Finset.mem_biUnion.mpr ⟨f.val.natDegree,Finset.mem_range.mpr (by omega),
    (mem_monicDegreeSet K _ f).mpr rfl⟩

/-- The cumulative coefficients sum to the singular series,
proved by grouping actual monic polynomials by degree. -/
theorem eulerHCoeff_sum_eq_singular (h : Polynomial K) (hh : h ≠ 0)
    (hq : 4 ≤ fieldSize K) :
    HasSum (eulerHCoeff K h) (singularSeries K h) := by
  have hs := monicHWeight_at_one_summable K h hh hq
  have hsum := hs.hasSum
  rw [monicHWeight_tsum_eq_singular K h hh hq] at hsum
  have hlim := hsum.comp (monicBelowSet_cofinal K)
  change Tendsto (fun N : ℕ => (monicBelowSet K N).sum
    (monicHWeight K h (fieldSize K)⁻¹)) atTop (𝓝 (singularSeries K h)) at hlim
  simp_rw [monicBelowSet_weight] at hlim
  have hnorm : Summable (fun j => ‖eulerHCoeff K h j‖) := by
    have ht := (eulerDecayRate_pos K).le
    have ht' : eulerDecayRate K < 1 := lt_of_le_of_lt (eulerDecayRate_le_half K hq) (by norm_num)
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _
      ((summable_geometric_of_lt_one ht ht').mul_left
        (eulerMassConst K*(2:ℝ)^(primeDivisors K h).card))
    intro j
    simpa only [Real.norm_eq_abs] using eulerHCoeff_bound K h hh hq j
  exact (hasSum_iff_tendsto_nat_of_summable_norm hnorm).mpr hlim

theorem eulerDerivative_sum_eq_singular (h : Polynomial K) (hh : h ≠ 0)
    (hq : 4 ≤ fieldSize K) :
    HasSum (eulerDerivativeCoeff K h) (-singularSeries K h) := by
  let B := eulerMassConst K*(2:ℝ)^(primeDivisors K h).card
  let t := eulerDecayRate K
  have ht : 0 ≤ t := (eulerDecayRate_pos K).le
  have ht' : t < 1 := lt_of_le_of_lt (eulerDecayRate_le_half K hq) (by norm_num)
  have hnorm : Summable (fun j => ‖eulerDerivativeCoeff K h j‖) := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _
      (eulerWeightedDerivative_summable K h hh hq)
    intro j
    rw [Real.norm_eq_abs]
    unfold eulerWeightedDerivative
    calc
      _ = |eulerDerivativeCoeff K h j| * 1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.one_le_rpow (fieldSize_gt_one K).le (by positivity)) (abs_nonneg _)
  have hlast : Tendsto (fun N : ℕ => (N:ℝ)*eulerHCoeff K h N) atTop (𝓝 0) := by
    have hlim : Tendsto (fun N : ℕ => B*((N:ℝ)*t^N)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_self_mul_const_pow_of_lt_one ht ht').const_mul B
    have hpt : ∀ N : ℕ, ‖(N:ℝ)*eulerHCoeff K h N‖ ≤ B*((N:ℝ)*t^N) := by
      intro N
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity)]
      calc
        _ ≤ (N:ℝ)*(B*t^N) := mul_le_mul_of_nonneg_left (eulerHCoeff_bound K h hh hq N) (by positivity)
        _ = _ := by ring
    apply tendsto_iff_dist_tendsto_zero.mpr
    simpa only [dist_eq_norm,sub_zero] using
      (squeeze_zero (fun N : ℕ => norm_nonneg ((N:ℝ)*eulerHCoeff K h N)) hpt hlim)
  have hpartial := (eulerHCoeff_sum_eq_singular K h hh hq).tendsto_sum_nat
  have hlim : Tendsto (fun N : ℕ => ∑ j ∈ Finset.range (N+1),eulerDerivativeCoeff K h j)
      atTop (𝓝 (-singularSeries K h)) := by
    simp_rw [euler_derivative_telescoping]
    simpa only [zero_sub] using hlast.sub hpartial
  have hactual := hnorm.of_norm.hasSum
  have hlim' := hactual.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have he := tendsto_nhds_unique hlim' hlim
  exact he ▸ hactual

/-- All three fields of the former EulerCoefficientInput are
now consequences of finite-field arithmetic and summability. -/
theorem eulerCoefficientInput_proved (hq : 4 ≤ fieldSize K) :
    EulerCoefficientInput K :=
  ⟨fun h hh => eulerDerivative_sum_eq_singular K h hh hq,
    fun h hh => eulerWeightedDerivative_summable K h hh hq,
    eulerDerivative_weightedUniform K hq⟩

theorem prime_pairs_from_regular_geometric_traces (p : ℕ) [CharP K p]
    (hfield : FieldSizeHypothesis K p)
    (S : ResidueTrace K) (R : RootTraceData K) (U : UnitTraceData K)
    (hbase : ResidueBaseIdentity K S) (hr : RootTraceFormula K S R)
    (hw : RootLowWeights K R) (hh : BoundaryHighComparison K R)
    (hu : UnitTraceFormula K S U) (hc : UnitCoefficientBound K U)
    (hl : LerayMultiplicity K U) (hq : QuadricBettiInput K U)
    (H : RegularLongTraceInput K p hfield.1) :
    ∃ c : ℝ, 0 < c ∧ TheoremOne K ∧ PrimePairAsymptotic K c := by
  have hp : 3 ≤ p := by
    have hp2 := hfield.1.two_le
    obtain ⟨k,hk⟩ := hfield.2.1
    omega
  have hB := paper_base_large p hp
  have hq4 : 4 ≤ fieldSize K := by
    have hq' : paperBase p ^ 2 < fieldSize K := hfield.2.2
    nlinarith only [hq', hB, sq_nonneg (paperBase p - 4096)]
  exact prime_pairs_from_regular_traces K p hfield S R U hbase hr hw hh hu hc hl hq H
    (eulerCoefficientInput_proved K hq4)

#print axioms monicHWeight_at_one_summable
#print axioms box_tendsto_singular_product
#print axioms monicHWeight_hasProd
#print axioms monicHWeight_tsum_eq_singular
#print axioms mem_monicDegreeSet
#print axioms monicDegreeSet_weight
#print axioms monicBelowSet_weight
#print axioms monicBelowSet_cofinal
#print axioms eulerHCoeff_sum_eq_singular
#print axioms eulerDerivative_sum_eq_singular
#print axioms eulerCoefficientInput_proved
#print axioms prime_pairs_from_regular_geometric_traces

end
end TwinGoldFqt
