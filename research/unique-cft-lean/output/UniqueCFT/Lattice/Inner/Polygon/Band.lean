module

public import UniqueCFT.Entropy.Inner.Polygon.Subarc
public import UniqueCFT.Lattice.Inner.Radial.Lower
public import UniqueCFT.Lattice.Loop.ForceSolo
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A middle arc is controlled by averaging a smaller isolated
shoulder over its own fixed inner band. The additional straight
charge on that band is paid with the unit power mask. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open Filter Set MeasureTheory Real
open UniqueCFT.Geometry.Polygon
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep Inner Loop QFTModel.Ising3D
open UniqueCFT.Entropy.Sweep.Inner.Polygon Shoulder WingMotion

namespace PolygonLabel

variable {ν : CriticalState} {n : ℕ} {α p a b q s θ φ : ℝ}


def solo (ν : CriticalState) (a s : ℝ) :=
  soloError (planeEntropy ν) (exp s) a

def angularError (ν : CriticalState) (a s θ : ℝ) :=
  arc (planeEntropy ν) (exp s) a θ - fullCharge (planeEntropy ν) (exp s) θ

theorem angularError_nonneg (ν : CriticalState) (ha : a ∈ Ioo 0 π)
    (hθ : θ ∈ Ioc 0 (a/2)) (s : ℝ) : 0 ≤ angularError ν a s θ := by
  rw [angularError,WingMotion.arc,sub_nonneg,mul_left_comm,←mul_assoc]
  exact isolated_fullCharge (planeStripEntropy ν) (planeEntropy_horizontalFlip ν)
    (planeExteriorDecay ν) (exp_pos _) ha.1 ha.2 ⟨hθ.1,hθ.2.trans (half_le_self ha.1.le)⟩

theorem angularError_integrable (ν : CriticalState) (ha : 0 < a) (s : ℝ) :
    IntegrableOn (angularError ν a s) (Ioc 0 (a/2)) :=
  (arc_integrable (planeStripEntropy ν) _ _ (half_pos ha).le).sub'
    (charge_integrable (planeStripEntropy ν) _ _)

theorem solo_nonneg (ν : CriticalState) (ha : a ∈ Ioo 0 π) (s : ℝ) : 0 ≤ solo ν a s :=
  soloError_nonneg (planeStripEntropy ν) (planeEntropy_horizontalFlip ν)
    (planeExteriorDecay ν) (exp_pos _) ha.1 ha.2

theorem solo_measurable (ν : CriticalState) (a : ℝ) : Measurable (solo ν a) :=
  measurable_soloError (planeStripEntropy ν) measurable_exp measurable_const

theorem band_mask (hp : p ∈ Ioc (0:ℝ) 1) (hb : b ∈ Ioc (0:ℝ) 1)
    (hφ : φ ∈ Ioc (b/4) (b/2)) : b/4 ≤ min (φ^p) 1 := by
  have hφ' : 0 < φ := by linarith only [hb.1,hφ.1]
  exact le_min (hφ.1.le.trans (self_le_rpow_of_le_one hφ'.le
    (by linarith only [hb.2,hφ.2]) hp.2)) (by linarith only [hb.2])

theorem band_charge (ν : CriticalState) (hp : p ∈ Ioc (0:ℝ) 1)
    (hb : b ∈ Ioc (0:ℝ) 1) (s : ℝ) :
    (∫ φ in Ioc (b/4) (b/2), fullCharge (planeEntropy ν) (exp s) φ) ≤
      (b/4)⁻¹ * cutSlope ν (baseMask p) s := by
  have hb' : 0 < b/4 := by linarith only [hb.1]
  have hs : Ioc (b/4) (b/2) ⊆ Ioo (0:ℝ) (π/2) :=
    fun _ hx => ⟨hb'.trans hx.1,by linarith only [hb.2,hx.2,pi_gt_three]⟩
  have hx := powerCut_valid hp.1.le zero_lt_one
  have hm : IntegrableOn (fun θ => min (θ^p) 1 * fullProfile (planeEntropy ν) (exp s) θ)
      (Ioo 0 (π/2)) := by
    simpa only [powerCut,div_one] using
      integrable_fullProfile (planeStripEntropy ν).site hx (exp s)
  have hi := (charge_integrable (planeStripEntropy ν) (exp s) (b/2)).mono_set
    (Ioc_subset_Ioc_left hb'.le)
  rw [baseMask,cutSlope_profile ν hx,le_inv_mul_iff₀ hb',← integral_const_mul]
  simp only [powerCut,div_one]
  refine (integral_mono_ae (hi.const_mul (b/4)) (hm.mono_set hs) ?_).trans
    (setIntegral_mono_set hm ?_ (.of_forall fun _ hz => hs hz))
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with φ hφ
    have he := charge_nonneg (planeStripEntropy ν) (exp_pos s)
      ⟨(hs hφ).1,(hs hφ).2.trans (half_lt_self pi_pos)⟩
    exact mul_le_mul (band_mask hp hb hφ) (le_mul_of_one_le_left he one_le_two) he
      (hb'.le.trans (band_mask hp hb hφ))
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
  exact mul_nonneg (le_min (rpow_nonneg hθ.1.le _) zero_le_one)
    (fullProfile_nonneg ν (exp_pos _) hθ)

theorem band_arc (ν : CriticalState) (hp : p ∈ Ioc (0:ℝ) 1)
    (hb : b ∈ Ioc (0:ℝ) 1) (s : ℝ) :
    (∫ φ in Ioc (b/4) (b/2), arc (planeEntropy ν) (exp s) b φ) ≤
      solo ν b s + (b/4)⁻¹ * cutSlope ν (baseMask p) s := by
  have hb' : b ∈ Ioo 0 π := ⟨hb.1,by linarith only [hb.2,pi_gt_three]⟩
  have hs : Ioc (b/4) (b/2) ⊆ Ioc 0 (b/2) :=
    Ioc_subset_Ioc_left (by linarith only [hb.1])
  have hi := angularError_integrable ν hb.1 s
  have hh : (∫ φ in Ioc (b/4) (b/2), angularError ν b s φ) ≤ solo ν b s :=
    setIntegral_mono_set hi ((ae_restrict_mem measurableSet_Ioc).mono
      fun _ hφ => angularError_nonneg ν hb' hφ s) (.of_forall fun _ hz => hs hz)
  unfold angularError at hh
  rw [integral_sub ((arc_integrable (planeStripEntropy ν) _ _ (half_pos hb.1).le).mono_set hs)
    ((charge_integrable (planeStripEntropy ν) _ _).mono_set hs)] at hh
  exact (sub_le_iff_le_add.mp hh).trans (add_le_add_right (band_charge ν hp hb s) _)

end PolygonLabel
end UniqueCFT.Selection.FiniteArm
end
