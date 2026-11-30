module

public import NonzeroQFT.HankelBump

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Group.Integral

/-! Product mollifiers on configuration space. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open MeasureTheory OsterwalderSchraderAxiom Set

/-- The unit-mass product mollifier at the configuration `x`. -/
def configBump {n : ℕ} (x : Config 2 n) (r : ℝ) (hr : 0 < r) (y : Config 2 n) : ℝ :=
  ∏ i, unitBumpTest (x i) r hr (y i)

theorem configBump_nonneg {n : ℕ} (x : Config 2 n) (r : ℝ) (hr : 0 < r) (y : Config 2 n) :
    0 ≤ configBump x r hr y :=
  Finset.prod_nonneg fun i _ => (isUnitBumpAt_unitBumpTest (x i) r hr).nonneg (y i)

theorem configBump_support {n : ℕ} (x : Config 2 n) (r : ℝ) (hr : 0 < r) :
    Function.support (configBump x r hr) ⊆ Metric.closedBall x r := by
  intro y hy
  rw [closedBall_pi x hr.le]
  intro i _
  apply (isUnitBumpAt_unitBumpTest (x i) r hr).support
  exact fun h => hy (Finset.prod_eq_zero (Finset.mem_univ i) h)

theorem configBump_hasCompactSupport {n : ℕ} (x : Config 2 n) (r : ℝ) (hr : 0 < r) :
    HasCompactSupport (configBump x r hr) :=
  (isCompact_closedBall x r).of_isClosed_subset isClosed_closure
    (closure_minimal (configBump_support x r hr) Metric.isClosed_closedBall)

theorem configBump_continuous {n : ℕ} (x : Config 2 n) (r : ℝ) (hr : 0 < r) :
    Continuous (configBump x r hr) :=
  continuous_finsetProd _ fun i _ => (unitBumpTest (x i) r hr).continuous.comp (continuous_apply i)

theorem configBump_integrable {n : ℕ} (x : Config 2 n) (r : ℝ) (hr : 0 < r) :
    Integrable (configBump x r hr) volume :=
  (configBump_continuous x r hr).integrable_of_hasCompactSupport (configBump_hasCompactSupport x r hr)

theorem configBump_mass {n : ℕ} (x : Config 2 n) (r : ℝ) (hr : 0 < r) :
    (∫ y, configBump x r hr y) = 1 := by
  unfold configBump
  rw [integral_fintype_prod_volume_eq_prod]
  simp only [(isUnitBumpAt_unitBumpTest _ r hr).mass, Finset.prod_const_one]

theorem unitBumpTest_le (x : Point 2) (r : ℝ) (hr : 0 < r) (y : Point 2) :
    unitBumpTest x r hr y ≤ 8 / volume.real (Metric.closedBall x r) := by
  let b : ContDiffBump x := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have h : b.rOut ≤ 2 * b.rIn := by
    change r ≤ 2 * (r / 2)
    linarith
  have hb := b.normed_le_div_measure_closedBall_rOut (μ := volume) 2 h y
  change b.normed volume y ≤ _
  simpa [b, Point, Module.finrank_pi, show (2 : ℝ)^3 = 8 by norm_num] using hb

/-- The product profile has a uniform bound after multiplying by its supporting ball volume. -/
theorem configBump_le {n : ℕ} (x : Config 2 n) (r : ℝ) (hr : 0 < r) (y : Config 2 n) :
    configBump x r hr y ≤ (8 : ℝ)^n / volume.real (Metric.closedBall x r) := by
  calc
    configBump x r hr y ≤ ∏ i, 8 / volume.real (Metric.closedBall (x i) r) :=
      Finset.prod_le_prod₀ (fun i _ => (isUnitBumpAt_unitBumpTest (x i) r hr).nonneg (y i))
        (fun i _ => unitBumpTest_le (x i) r hr (y i))
    _ = (8 : ℝ)^n / volume.real (Metric.closedBall x r) := by
      simp only [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Measure.real]
      rw [volume_pi_closedBall x hr.le, ENNReal.toReal_prod]

/-- The centered unit bump is the translate of the same profile at the origin. -/
theorem unitBumpTest_add (x w : Point 2) (r : ℝ) (hr : 0 < r) :
    unitBumpTest (x + w) r hr = shiftProbe w (unitBumpTest x r hr) := by
  let b (c : Point 2) : ContDiffBump c := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have happ (y : Point 2) : b (x + w) y = b x (y - w) := by
    simp only [ContDiffBump.apply, b]
    congr 2
    abel
  have hint : (∫ y, b (x + w) y) = ∫ y, b x y := by
    simp_rw [happ]
    exact integral_sub_right_eq_self (b x) w
  ext y
  change (b (x + w)).normed volume y = (b x).normed volume (y - w)
  rw [ContDiffBump.normed_def, ContDiffBump.normed_def, happ, hint]

theorem unitBumpTest_eq_shiftProbe (x : Point 2) (r : ℝ) (hr : 0 < r) :
    unitBumpTest x r hr = shiftProbe x (unitBumpTest 0 r hr) := by
  simpa only [zero_add] using unitBumpTest_add 0 x r hr

theorem configBump_add {n : ℕ} (x w : Config 2 n) (r : ℝ) (hr : 0 < r) (y : Config 2 n) :
    configBump (x + w) r hr y = configBump x r hr (y - w) := by
  unfold configBump
  simp only [Pi.add_apply, Pi.sub_apply, unitBumpTest_add, shiftProbe_apply]

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
