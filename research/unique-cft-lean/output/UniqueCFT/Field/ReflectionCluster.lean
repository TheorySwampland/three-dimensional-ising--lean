module

public import UniqueCFT.Field.ReflectionRadial
import IsingI.UniversalCluster
import IsingI.UniversalOS
import IsingI.Universal
import IsingI.Mesh
import IsingI.Moments

/-! Decay of the two-point profile by cluster decomposition. A uniform
positive lower bound on the radial kernel would persist between any two
disjoint, nonnegative unit-mass windows, even arbitrarily far apart. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter Metric MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (shiftProbe unitBumpTest unitBumpTest_eq_shiftProbe configBump_nonneg configBump_support
    configBump_mass configBump_integrable configBump_hasCompactSupport)
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel}

/-- Translation of one test to infinity kills the mixed second moment.
The change from the selection test preserves this zero limit. -/
theorem tendsto_translated_pair_zero (hμ : IsSubsequentialScalingLimit ν p a μ)
    (f g : RealTest) :
    Tendsto (fun v : Point 2 => mixedMoment μ ![f, shiftProbe v g])
      (cocompact (Point 2)) (𝓝 0) := by
  obtain ⟨η, c, _, ht, he⟩ := IsingI.normalized_to_selection hμ
  obtain ⟨N, _, _, hN⟩ := IsingI.selection_real_to_inverse ht
  have hzero := IsingI.centered_of_selection (ν := ν) (N := N) hN
    (IsingI.mixed_moments_converge ν IsingI.selectionTest _ η hN).1 f
  have hc := IsingI.polynomialCluster_of_tangent (ν := ν) (N := N) hN 1 1
    (fun _ => f) (fun _ => g) (fun v _ => shiftProbe v g) (fun _ _ _ => rfl)
  simp only [Fin.prod_univ_one, hzero, zero_mul] at hc
  rw [he]
  simp only [mixedMoment_rescale]
  simpa only [mixedMoment, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_zero] using hc.const_mul (c ^ 2)

private def pairWindow (v : Point 2) (i : Fin 2) : RealTest :=
  unitBumpTest (![0, v] i) 1 one_pos

private theorem pairWindow_separated {v : Point 2} (hv : 2 < ‖v‖) :
    ∀ y ∈ tsupport (productWeight (pairWindow v)), Function.Injective y := by
  intro y hy
  have hs : y ∈ closedBall (![0, v] : Config 2 2) 1 :=
    closure_minimal (configBump_support ![0, v] 1 one_pos) isClosed_closedBall hy
  have hb := (dist_pi_le_iff zero_le_one).mp (mem_closedBall.mp hs)
  have hne : y 0 ≠ y 1 := by
    intro he
    have hd : dist v 0 ≤ dist v (y 1) + dist (y 1) 0 := dist_triangle _ _ _
    have ht : dist (y 0) 0 ≤ 1 := hb 0
    have ht' : dist (y 1) v ≤ 1 := hb 1
    rw [dist_zero_right, dist_comm v (y 1)] at hd
    rw [he] at ht
    linarith
  intro i j he
  fin_cases i <;> fin_cases j <;> first | rfl | exact (hne he).elim | exact (hne he.symm).elim

private theorem pairWindow_lower_bound (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hK : RepresentsSeparatedMoments μ K) {v : Point 2} (hv : 2 < ‖v‖)
    {ε : ℝ} (h : ∀ s : ℝ, 0 < s → ε ≤ radial K s) :
    ε ≤ mixedMoment μ (pairWindow v) := by
  have hd := pairWindow_separated hv
  obtain ⟨hi, hm⟩ := productWeight_integral hK (pairWindow v)
    (configBump_hasCompactSupport ![0, v] 1 one_pos) hd
  have hmass : (∫ y, productWeight (pairWindow v) y) = 1 :=
    configBump_mass ![0, v] 1 one_pos
  have hw : Integrable (productWeight (pairWindow v)) volume :=
    configBump_integrable ![0, v] 1 one_pos
  rw [← hm]
  calc
    ε = ∫ y, ε * productWeight (pairWindow v) y := by
      rw [integral_const_mul, hmass, mul_one]
    _ ≤ _ := by
      apply integral_mono (hw.const_mul ε) hi
      intro y
      by_cases hz : productWeight (pairWindow v) y = 0
      · simp [hz]
      have hn : y 0 ≠ y 1 := (hd y (subset_tsupport _ hz)).ne (by decide)
      apply mul_le_mul_of_nonneg_right _ (configBump_nonneg ![0, v] 1 one_pos y)
      have he : ![y 0, y 1] = y := by
        funext i
        fin_cases i <;> rfl
      rw [← he, radial_pair hμ hK hn]
      exact h _ (radius_pos_of_ne _ (sub_ne_zero.mpr hn.symm))

/-- Pointwise clustering follows from smeared clustering and the transverse
two-point reflection inequality. -/
theorem radial_tendsto_zero (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hK : RepresentsSeparatedMoments μ K) : Tendsto (radial K) atTop (𝓝 0) := by
  let f := unitBumpTest 0 1 one_pos
  have hpair : Tendsto (fun v : Point 2 => mixedMoment μ (pairWindow v))
      (cocompact (Point 2)) (𝓝 0) := by
    refine (tendsto_translated_pair_zero hμ f f).congr fun v => ?_
    apply congrArg (mixedMoment μ)
    funext i
    fin_cases i
    · rfl
    · exact (unitBumpTest_eq_shiftProbe v 1 one_pos).symm
  have hn : Tendsto (fun v : Point 2 => ‖v‖) (cocompact (Point 2)) atTop := by
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_norm_atTop_iff_cobounded.mpr tendsto_id
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨v, hv, hm⟩ := ((hn.eventually (eventually_gt_atTop 2)).and
    (hpair.eventually_lt_const hε)).exists
  obtain ⟨s, hs, hlt⟩ : ∃ s : ℝ, 0 < s ∧ radial K s < ε := by
    by_contra! h
    exact hm.not_ge (pairWindow_lower_bound hμ hK hv h)
  filter_upwards [eventually_ge_atTop s] with t ht
  have ht' := hs.trans_le ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (radial_nonneg hμ hK ht')]
  exact (radial_antitone hμ hK hs ht' ht).trans_lt hlt

end UniqueCFT
end
