module

public import UniqueCFT.Lattice.Loop.CapMass

/-! One aperture at the actual lattice scale. Rescaling the power
weight by the aperture controls the angular remainder, before or
after averaging in logarithmic time. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm.PolygonLabel

open Filter Set MeasureTheory Real Loop QFTModel.Ising3D
open UniqueCFT.Entropy.Sweep Inner

variable {α p ε θ : ℝ}

theorem capWeight_base (hp : 0 < p) (he : ε ∈ Ioc (0 : ℝ) 1) (hθ : 0 < θ) :
    capWeight p ε θ ≤ ε^(-p) * powerCut p 1 θ := by
  rw [powerCut, div_one, mul_min_of_nonneg _ _ (rpow_nonneg he.1.le _), mul_one]
  refine le_min ?_ ?_
  · rw [rpow_neg he.1.le, ← div_eq_inv_mul, ← div_rpow hθ.le he.1.le]
    exact min_le_left _ _
  have hu : capWeight p ε θ ≤ 1 := by
    rcases le_total θ ε with h | h
    · exact (min_le_left _ _).trans
        (rpow_le_one (div_pos hθ he.1).le ((div_le_one he.1).mpr h) hp.le)
    exact (min_le_right _ _).trans ((div_le_one hθ).mpr h)
  exact hu.trans (one_le_rpow_of_pos_of_le_one_of_nonpos he.1 he.2 (neg_nonpos.mpr hp.le))

theorem capMass_base (ν : CriticalState) (hp : 0 < p) (he : ε ∈ Ioc (0 : ℝ) 1) (t : ℝ) :
    capMass ν p ε t ≤ ε^(-p) * cutSlope ν (baseMask p) t := by
  have hm := powerCut_valid hp.le zero_lt_one
  have hi := integrable_fullProfile (planeEntropy_siteBound ν) hm (exp t)
  rw [capMass, baseMask, cutSlope_profile ν hm, ← integral_const_mul]
  refine integral_mono_ae (capMass_integrable ν hp he.1 t) (hi.const_mul _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (capWeight_base hp he hθ.1)
    (fullProfile_nonneg ν (exp_pos t) hθ)

theorem capMean_base (ν : CriticalState) (hα : 0 < α) (hp : 0 < p)
    (he : ε ∈ Ioc (0 : ℝ) 1) (t : ℝ) :
    capMean ν α p ε t ≤ ε^(-p) * baseReading ν α p t := by
  have hm : Horizontal (baseMask p) 1 :=
    ⟨powerCut_valid hp.le zero_lt_one,fun r _ => angleMask_add _ r⟩
  have hi := hm.slope_weighted ν hα t
  rw [capMean_eq ν hα hp he.1, baseReading, cutReading, smooth, smooth, ← integral_const_mul]
  refine integral_mono (capMass_weighted ν hα hp he.1 t) (Integrable.const_mul hi _) fun v => ?_
  rw [mul_left_comm (ε^(-p))]
  exact mul_le_mul_of_nonneg_left (capMass_base ν hp he (t+v)) (timeKernel_nonneg hα v)

end UniqueCFT.Selection.FiniteArm.PolygonLabel
end
