module

public import StressTensor.Separation.Plane
public import StressTensor.Separation.Polar
public import StressTensor.Shear.Matrix.Scale
public import StressTensor.Shear.Projection
public import StressTensor.RadialAnalytic.Pair
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.Linarith

/-! The planar restriction of the two-magnet state transforms level by
level with the radial power and the physical polar angle. The formula
also holds for the vacuum and does not use positivity of the level. -/

@[expose] public section
noncomputable section
namespace StressTensor.RadialAnalytic

open QFTInfra.Foundation UniqueCFT.Radial Separation Shear Shear.Element
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ r : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)
    {z : Point 2} {m : Space μ}

theorem pair_contracted (hm : Mode hcf.1 Δ m) (q : ℝ) (hp : 0 < radius z)
    (hz : radius z < 2) (hr : 0 < r) (hr' : r ≤ 1) :
    component hcf.1 q (pair hμ hcf.1 m (r • z)) =
      r^(q-2*Δ) • component hcf.1 q (pair hμ hcf.1 m z) := by
  have ht := neg_nonneg.mpr (Real.log_nonpos hr.le hr')
  have h := component_scale hμ hcf q ht (pair hμ hcf.1 m z)
  rw [pair_scale hμ hcf hm hp hz ht,map_smul,neg_neg,Real.exp_log hr,
    ← Real.rpow_def_of_pos hr,← Real.rpow_def_of_pos hr] at h
  rw [Real.rpow_sub hr,div_eq_inv_mul,mul_smul,← h,
    inv_smul_smul₀ (Real.rpow_pos_of_pos hr _).ne']

theorem pair_ray (hm : Mode hcf.1 Δ m) (q : ℝ) (hz : radius z = 1)
    (hr : 0 < r) (hr' : r < 2) :
    component hcf.1 q (pair hμ hcf.1 m (r • z)) =
      r^(q-2*Δ) • component hcf.1 q (pair hμ hcf.1 m z) := by
  rcases le_total r 1 with h|h
  · exact pair_contracted hμ hcf hm q (by rw [hz]; norm_num) (by rw [hz]; norm_num) hr h
  have he : radius (r • z) = r := by rw [radius_scale hr,hz,mul_one]
  have hh := pair_contracted hμ hcf hm q (he.symm ▸ hr : 0 < radius (r • z))
    (he.trans_lt hr') (inv_pos.mpr hr) (inv_le_one_of_one_le₀ h)
  rw [inv_smul_smul₀ hr.ne',Real.inv_rpow hr.le] at hh
  rw [hh,smul_inv_smul₀ (Real.rpow_pos_of_pos hr _).ne']

theorem pair_plane (hm : Mode hcf.1 Δ m) (hi : ∀ v, reflect hμ v m = m)
    (q : ℝ) (u : ℂ) (hu : annulus u) :
    component hcf.1 q (pair hμ hcf.1 m (planar u)) =
      ‖u‖ ^ (q - 2*Δ) • turn hμ 0 1 (u.arg / 2)
        (component hcf.1 q (pair hμ hcf.1 m (planar 1))) := by
  have he : planar u = ‖u‖ • planar (wave 1 u.arg) := by
    rw [← map_smul,wave,Int.cast_one,one_mul,Complex.real_smul,
      Complex.norm_mul_exp_arg_mul_I]
  have hz : radius (planar (wave 1 u.arg)) = 1 := by rw [planar_radius,wave_norm]
  rw [he,pair_ray hμ hcf hm q hz hu.1 hu.2,planar_turn,planar_one,turn_apply,
    component_reflect hμ hcf,component_reflect hμ hcf,pair_reflect hμ hcf.1 hm hi,
    pair_reflect hμ hcf.1 hm hi]
  rfl

theorem pair_component (hm : Mode hcf.1 Δ m) (hi : ∀ v, reflect hμ v m = m) :
    ∀ q, 0 < q → ∀ u, annulus u →
      component hcf.1 q (pair hμ hcf.1 m (planar u)) =
        ‖u‖ ^ (q - 2*Δ) • turn hμ 0 1 (u.arg / 2)
          (component hcf.1 q (pair hμ hcf.1 m (planar 1))) :=
  fun q _ => pair_plane hμ hcf hm hi q

theorem pair_smooth (hm : Mode hcf.1 Δ m) (n : ℕ) :
    ContDiffAt ℝ n (fun u => pair hμ hcf.1 m (planar u)) 1 :=
  ((pair_analytic hμ hcf hm).fun_comp_of_eq (planar.analyticAt _) planar_one).contDiffAt

end StressTensor.RadialAnalytic
end
