module

public import UniqueCFT.Lattice.Inner.Polygon.Band
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A fixed positive subarc controls all middle roots of any
sufficiently large exterior angle. Near the end of the arc we use
the exact sine weight and retain coefficient one. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open Filter Set MeasureTheory Real
open UniqueCFT.Geometry.Polygon
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep Inner Loop QFTModel.Ising3D
open UniqueCFT.Entropy.Sweep.Inner.Polygon Shoulder WingMotion

namespace PolygonLabel

variable {ν : CriticalState} {n : ℕ} {α p a b q s θ φ : ℝ}


def bandWeight (b : ℝ) := b/4 * (2/π * (b/4))

def bandError (ν : CriticalState) (p b a s : ℝ) :=
  (bandWeight b)⁻¹ * (solo ν a s + (b/4)⁻¹ * cutSlope ν (baseMask p) s)

theorem bandWeight_pos (hb : 0 < b) : 0 < bandWeight b := by
  unfold bandWeight
  positivity

theorem bandError_nonneg (ν : CriticalState) (p : ℝ) (hb : 0 < b)
    (ha : a ∈ Ioo 0 π) (s : ℝ) : 0 ≤ bandError ν p b a s :=
  mul_nonneg (inv_nonneg.mpr (bandWeight_pos hb).le)
    (add_nonneg (solo_nonneg ν ha s) (mul_nonneg (by positivity)
      ((horizontal_angle (powerTest p)).slope_bounds ν s).1))

theorem middle_point (ν : CriticalState) (hn : 2 ≤ n) (ht : exp s < q)
    (hb : b ∈ Ioc (0:ℝ) 1) (hu : b ≤ turn n / 2)
    (hθ : θ ∈ Ioo (b/2) (turn n/2)) (hφ : φ ∈ Ioc (b/4) (b/2)) :
    2/π * (b/4) * ((exp s)^2 * radialDrop ν n q s θ) ≤
      WingMotion.arc (planeEntropy ν) (exp s) b φ := by
  have hh : φ ∈ Icc 0 b := ⟨by linarith only [hφ.1,hb.1],hφ.2.trans (half_le_self hb.1.le)⟩
  have hφ' := hh.2.trans_lt (by linarith only [hb.2,pi_gt_three] : b < π)
  have hθ' : θ ∈ Ioo 0 π :=
    ⟨by linarith only [hθ.1,hb.1],by linarith only [hθ.2,(turn_half hn).2,pi_pos]⟩
  have hx : 2/π * (b/4) ≤ sin φ :=
    (mul_le_mul_of_nonneg_left hφ.1.le (by positivity : 0 ≤ 2/π)).trans
      (mul_le_sin hh.1 (by linarith only [hφ',hφ.2,hb.2,pi_gt_three]))
  have hm : radialDrop ν n q s θ ≤ isolated (planeEntropy ν) (exp s) b φ :=
    subarc_bound (planeStripEntropy ν) (planeEntropy_horizontalFlip ν) (planeExteriorDecay ν)
      (exp_pos _) ⟨hb.1,by linarith only [hb.2,pi_gt_three]⟩ hh (hφ.2.trans hθ.1.le)
      (by linarith only [hu,hθ.2,hh.1]) _
  exact mul_le_mul hx (mul_le_mul_of_nonneg_left hm (sq_nonneg _))
    (mul_nonneg (sq_nonneg _) (radialDrop_nonneg ν hn ht hθ'))
    (sin_nonneg_of_nonneg_of_le_pi hh.1 hφ'.le)

theorem middle_bound (ν : CriticalState) (hn : 2 ≤ n) (ht : exp s < q)
    (hp : p ∈ Ioc (0:ℝ) 1) (hb : b ∈ Ioc (0:ℝ) 1) (hu : b ≤ turn n / 2)
    (hθ : θ ∈ Ioo (b/2) (turn n/2)) :
    (exp s)^2 * radialDrop ν n q s θ ≤ bandError ν p b b s := by
  have hd : b/4 ≤ b/2 := by linarith only [hb.1]
  have hi := (arc_integrable (planeStripEntropy ν) (exp s) b (half_pos hb.1).le).mono_set
    (Ioc_subset_Ioc_left (by linarith only [hb.1] : 0 ≤ b/4))
  have he := integral_mono_ae (integrable_const _ ) hi
    ((ae_restrict_mem measurableSet_Ioc).mono fun _ hφ => middle_point ν hn ht hb hu hθ hφ)
  rw [setIntegral_const,volume_real_Ioc,max_eq_left (sub_nonneg.mpr hd),smul_eq_mul] at he
  rw [bandError,le_inv_mul_iff₀ (bandWeight_pos hb.1),bandWeight,mul_assoc]
  rw [show b/2-b/4=b/4 by ring] at he
  exact he.trans (band_arc ν hp hb s)

theorem tip_point (ν : CriticalState) (ha : a ∈ Ioo 0 π) (ht : a ≤ turn n)
    (hθ : θ ∈ Ioc 0 (a/2)) (q s : ℝ) :
    sin θ * ((exp s)^2 * radialDrop ν n q s θ) ≤
      fullCharge (planeEntropy ν) (exp s) θ + angularError ν a s θ := by
  have hh := hθ.2.trans (half_le_self ha.1.le)
  rw [angularError,add_sub_cancel]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (subarc_bound (planeStripEntropy ν) (planeEntropy_horizontalFlip ν) (planeExteriorDecay ν)
      (exp_pos _) ha ⟨hθ.1.le,hh⟩ le_rfl (by rwa [sub_self,add_zero]) _) (sq_nonneg _))
    (sin_nonneg_of_nonneg_of_le_pi hθ.1.le (hh.trans ha.2.le))

end PolygonLabel
end UniqueCFT.Selection.FiniteArm
end
