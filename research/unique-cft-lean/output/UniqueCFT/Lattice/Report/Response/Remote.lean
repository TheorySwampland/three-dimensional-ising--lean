module

public import UniqueCFT.Lattice.Report.Response.Calibration
public import UniqueCFT.Lattice.Mirror.Cylinder
public import UniqueCFT.Lattice.ExternalField.Double
public import UniqueCFT.Lattice.Wiring.Axial
import NonGaussianQFT.Fourier.Energy
import NonGaussianQFT.Mirror.MMS
import NonGaussianQFT.Scale.Ratio
import NonzeroQFT.FreeSpin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! A single remote spin tests a local reading in its first absolute
moment. The same two-point function occurs in the numerator estimate
and in the denominator of the response ratio. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Response

open Filter MeasureTheory Mixing
open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open IsingI.BoxHit (density density_pos)
open scoped Topology

variable (ν : CriticalState) {C : ℝ} {b n : ℕ} {y : Site}

/-- Response to a distant spin, before multiplication by the cell scale. -/
def ratio (ν : CriticalState) (y : Site) (F : SpinConfiguration → ℝ) : ℝ :=
  (∫ σ, F σ * spinValue σ y ∂ν.val.toMeasure) / spinCorrelation ν y

theorem spin_local (y : Site) : SpinLocal {y} (fun σ => spinValue σ y) := by
  intro σ τ h
  simp only [spinValue, h y (Finset.mem_singleton_self y)]

theorem correlation_pos (y : Site) : 0 < spinCorrelation ν y :=
  ν.hasEnergyBound.spinCorrelation_pos ν.selectionMMS y

set_option maxHeartbeats 600000 in
private theorem remote_pair (h : DoubleCrossRatio ν b C) (hc : 0 < C)
    (hn : 0 < n) (hy : b*n + b*1 ≤ latticeRadius y)
    {F : SpinConfiguration → ℝ} (hf : SpinLocal (box n) F) :
    |∫ σ, F σ * spinValue σ y ∂ν.val.toMeasure| ≤
      C / (Real.sqrt (density ν n) * Real.sqrt (density ν 1)) * spinCorrelation ν y *
        (∫ σ, |F σ| ∂ν.val.toMeasure) := by
  have hs : ∀ i ∈ box n, latticeRadius (i - 0) ≤ n := fun _ hi => by
    rw [sub_zero]
    exact mem_box_iff_latticeRadius_le.mp hi
  have ht : ∀ i ∈ ({y} : Finset Site), latticeRadius (i-y) ≤ 1 := by
    intro i hi
    rw [Finset.mem_singleton.mp hi, sub_self, latticeRadius_eq_zero.mpr rfl]
    decide
  have hcov := integral_covariance_le_of_eventually ν hf (spin_local y)
    (C := C / (Real.sqrt (density ν n) * Real.sqrt (density ν 1)) * spinCorrelation ν y)
  have habs : ∀ σ, |spinValue σ y| = 1 := fun σ => by cases e : σ y <;> simp [spinValue,e]
  simp only [ν.integral_spinValue, mul_zero, sub_zero, habs, integral_const,
    probReal_univ, one_smul, mul_one] at hcov
  apply hcov
  filter_upwards [eventually_subset_box (translate 0 (box (b*n))),
    eventually_subset_box (translate y (box (b*1)))] with N ho hp
  have hbound := h (box N) 0 y n 1 hn zero_lt_one ho hp (by rwa [sub_zero])
    (inside (box N) 0 n) (inside (box N) y 1)
      (fun _ hi => mem_inside.mp hi) (fun _ hi => mem_inside.mp hi) 0
  have hg : G (box N) 0 y ≤ spinCorrelation ν y := by
    simpa only [sub_zero] using G_le_spinCorrelation ν (box N) 0 y
  have hco := hbound.mono (blockWeight_nonneg _ _ _ _)
    (add_le_add_right (mul_le_mul_of_nonneg_left hg (by positivity)) 1)
  have hpos := correlation_pos ν y
  have hh := covariance_of_crossRatio hco (le_add_of_nonneg_right (by positivity))
    (hf.restrict_inside hs N) ((spin_local y).restrict_inside ht N)
  rw [add_sub_cancel_left] at hh
  exact hh

/-- A first-moment bound uniform in the local support and its radius. -/
theorem exists_ratio_bound :
    ∃ (b : ℕ) (K : ℝ), 2 ≤ b ∧ 0 < K ∧
      ∀ (n : ℕ), 0 < n → ∀ y : Site, b*n + b*1 ≤ latticeRadius y →
      ∀ F : SpinConfiguration → ℝ, SpinLocal (box n) F →
        |ratio ν y F| ≤ K / Real.sqrt (axialCorrelation ν n) *
          (∫ σ, |F σ| ∂ν.val.toMeasure) := by
  obtain ⟨b,C,hb,hc,h⟩ := exists_double_crossRatio ν
  have h₁ := density_pos ν (show 0 < 1 by decide)
  refine ⟨b,C * Real.sqrt 27 / Real.sqrt (density ν 1),hb,by positivity,?_⟩
  intro n hn y hy F hf
  have hd := density_pos ν hn
  have hp := correlation_pos ν y
  have he := Wiring.sqrt_axial_le_patchScale ν n
  rw [Wiring.patchScale_of_pos ν hn] at he
  have hu := Wiring.sqrt_axial_pos ν n
  rw [ratio, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  refine (remote_pair ν h hc hn hy hf).trans ?_
  rw [mul_right_comm _ (spinCorrelation ν y)]
  apply mul_le_mul_of_nonneg_right _ hp.le
  apply mul_le_mul_of_nonneg_right _ (integral_nonneg fun _ => abs_nonneg _)
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he
    (Real.sqrt_nonneg (density ν 1))) hc.le).trans_eq (by ring)

end UniqueCFT.Report.Response
end
