module

public import QFTModel.Ising3D.QuantumFieldTheory.Definition
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Integral.Pi

/-! Reading a smooth separated kernel by a nonnegative product test.
Each probe has integral one, and the joint support may be confined to an
arbitrarily small neighborhood. This step is independent of the lattice. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open MeasureTheory Filter Metric QFTInfra.Foundation QFTInfra.OsterwalderSchraderAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {n : ℕ} {μ : FieldLaw} {K : CorrelationKernel}

/-- Joint weight of a family of real one-point tests. -/
def productWeight (f : Fin n → RealTest) (y : Config 2 n) : ℝ := ∏ i, f i (y i)

theorem continuous_productWeight (f : Fin n → RealTest) : Continuous (productWeight f) :=
  continuous_finsetProd _ fun i _ => (f i).continuous.comp (continuous_apply i)

/-- Positive compact probes with a joint support in a prescribed ball. -/
private theorem exists_product_test (x : Config 2 n) {r : ℝ} (hr : 0 < r) :
    ∃ f : Fin n → RealTest, (∀ y, 0 ≤ productWeight f y) ∧
      (∫ y, productWeight f y) = 1 ∧ tsupport (productWeight f) ⊆ closedBall x r := by
  let b (i : Fin n) : ContDiffBump (x i) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let f (i : Fin n) : RealTest :=
    (b i).hasCompactSupport_normed.toSchwartzMap ((b i).contDiff_normed (μ := volume))
  have hmass (i : Fin n) : (∫ y, f i y) = 1 := (b i).integral_normed
  refine ⟨f, fun _ => Finset.prod_nonneg fun i _ => (b i).nonneg_normed _, ?_, ?_⟩
  · unfold productWeight
    rw [integral_fintype_prod_volume_eq_prod]
    simp only [hmass, Finset.prod_const_one]
  · apply closure_minimal _ isClosed_closedBall
    intro y hy
    apply (dist_pi_le_iff hr.le).mpr
    intro i
    have h : y i ∈ Function.support ((b i).normed volume) :=
      Finset.prod_ne_zero_iff.mp (Function.mem_support.mp hy) i (Finset.mem_univ i)
    rw [(b i).support_normed_eq] at h
    exact (mem_ball.mp h).le

private theorem distinct_near {x : Config 2 n} (hx : Function.Injective x) :
    ∀ᶠ y in 𝓝 x, Function.Injective y := by
  change ∀ᶠ y in 𝓝 x, ∀ i j : Fin n, y i = y j → i = j
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases h : i = j
  · exact Eventually.of_forall fun _ _ => h
  have hc : ContinuousAt (fun y : Config 2 n => y i - y j) x :=
    ((continuous_apply i).sub (continuous_apply j)).continuousAt
  filter_upwards [hc.eventually_ne (sub_ne_zero.mpr (hx.ne h))] with y hy
  exact fun e => (hy (sub_eq_zero.mpr e)).elim

/-- With compact support away from collisions, the mixed moment is an ordinary
real integral. The choice of representatives on the diagonals disappears. -/
theorem productWeight_integral (hK : RepresentsSeparatedMoments μ K)
    (f : Fin n → RealTest) (hc : HasCompactSupport (productWeight f))
    (hd : ∀ y ∈ tsupport (productWeight f), Function.Injective y) :
    Integrable (fun y => K n y * productWeight f y) volume ∧
      (∫ y, K n y * productWeight f y) = mixedMoment μ f := by
  obtain ⟨M, hM, hk⟩ := hK
  obtain ⟨_, t, ht, hm⟩ := hM n f
  have hs : tsupport (t : Config 2 n → ℂ) = tsupport (productWeight f) := by
    unfold tsupport
    congr 1
    ext y
    simp only [Function.mem_support, ht, productWeight, ne_eq, Complex.ofReal_eq_zero]
  have htc : HasCompactSupport (t : Config 2 n → ℂ) := by
    rw [HasCompactSupport, hs]
    exact hc
  have htd : Disjoint (tsupport (t : Config 2 n → ℂ)) (coincidenceLocus 2 n) := by
    rw [hs, Set.disjoint_left]
    rintro y hy ⟨i, j, hij, he⟩
    exact hij (hd y hy he)
  obtain ⟨hi, he⟩ := (hk n).2 t htc htd
  constructor
  · simpa only [ht, ← Complex.ofReal_mul, RCLike.re_to_complex, Complex.ofReal_re,
      productWeight] using hi.re
  · apply Complex.ofReal_injective
    simpa only [ht, ← Complex.ofReal_mul, integral_complex_ofReal, productWeight] using
      he.symm.trans hm

/-- A product test determines a separated kernel value within any positive
tolerance while every point in its support lies in a prescribed neighborhood. -/
theorem exists_product_test_near (hK : RepresentsSeparatedMoments μ K)
    {x : Config 2 n} (hx : Function.Injective x) {U : Set (Config 2 n)} (hU : U ∈ 𝓝 x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ f : Fin n → RealTest, (∀ y, 0 ≤ productWeight f y) ∧
      (∫ y, productWeight f y) = 1 ∧ HasCompactSupport (productWeight f) ∧
      tsupport (productWeight f) ⊆ U ∧ |mixedMoment μ f - K n x| < ε := by
  have hs := distinct_near hx
  have hc : ContinuousAt (K n) x := by
    obtain ⟨_, _, hk⟩ := hK
    exact (hk n).1.continuousOn.continuousAt hs
  have hclose := Metric.tendsto_nhds.mp hc (ε / 2) (half_pos hε)
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem hU (hs.and hclose))
  obtain ⟨f, hp, hm, hsub⟩ := exists_product_test x hr
  have hcompact : HasCompactSupport (productWeight f) :=
    (isCompact_closedBall x r).of_isClosed_subset (isClosed_tsupport _) hsub
  have hsep : ∀ y ∈ tsupport (productWeight f), Function.Injective y :=
    fun _ hy => (hball (hsub hy)).2.1
  refine ⟨f, hp, hm, hcompact, fun _ hy => (hball (hsub hy)).1, ?_⟩
  obtain ⟨hi, he⟩ := productWeight_integral hK f hcompact hsep
  have hi' := (continuous_productWeight f).integrable_of_hasCompactSupport (μ := volume) hcompact
  have heq : (∫ y, (K n y - K n x) * productWeight f y) = mixedMoment μ f - K n x := by
    simp_rw [sub_mul]
    rw [integral_sub hi (hi'.const_mul _), integral_const_mul, he, hm, mul_one]
  have hbound (y) : ‖(K n y - K n x) * productWeight f y‖ ≤ ε / 2 * productWeight f y := by
    by_cases hz : productWeight f y = 0
    · simp [hz]
    rw [norm_mul, Real.norm_of_nonneg (hp y)]
    apply mul_le_mul_of_nonneg_right _ (hp y)
    rw [← dist_eq_norm]
    exact (hball (hsub (subset_tsupport _ hz))).2.2.le
  have hh := norm_integral_le_of_norm_le (hi'.const_mul (ε / 2)) (Eventually.of_forall hbound)
  rw [heq, integral_const_mul, hm, mul_one, Real.norm_eq_abs] at hh
  exact hh.trans_lt (half_lt_self hε)

end UniqueCFT
end
