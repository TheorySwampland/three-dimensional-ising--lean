module

public import UniqueCFT.Entropy.Inner.Profile
public import UniqueCFT.Lattice.Inner.Symmetry
public import UniqueCFT.Lattice.FiniteArm.Reserve

/-! Angular representations of the physical Ising readings at a fixed
logarithmic radius. The definitions of the masked arm and its slope
still use the original finite-region entropies. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy Entropy.Sweep Entropy.Sweep.Inner QFTModel.Ising3D MeasureTheory Set
open scoped Real Topology

namespace Selection.FiniteArm
open Real

variable (ν : CriticalState) {ε p C η v a b : ℝ} {w : ℝ → ℝ}

theorem cutSlope_profile (hm : Mask (angleMask w) ε) (t : ℝ) :
    cutSlope ν (angleMask w) t =
      ∫ θ in Ioo 0 (π/2), w θ * fullProfile (planeEntropy ν) (exp t) θ :=
  armSlope_profile (planeStripEntropy ν) (planeEntropy_horizontalFlip ν) (exp_pos _) hm

theorem cutArm_profile (hm : Mask (angleMask w) ε) (hv : 0 ≤ v) (t : ℝ) :
    cutArm ν (angleMask w) v t =
      ∫ u in Ico 0 v, profileRemainder (planeEntropy ν) (exp t) w u :=
  armLimit_profile (planeStripEntropy ν) (planeEntropy_horizontalFlip ν) (exp_pos _) hm hv

theorem cutArm_deriv_profile (hm : Mask (angleMask w) ε) (hv : 0 ≤ v) (t : ℝ) :
    HasDerivWithinAt (fun u => cutArm ν (angleMask w) u t)
      (profileRemainder (planeEntropy ν) (exp t) w v) (Ici 0) v :=
  armLimit_deriv_profile (planeStripEntropy ν) (planeEntropy_horizontalFlip ν)
    (exp_pos _) hm hv

theorem cutContact_profile (hm : Mask (angleMask w) ε) (ha : 0 ≤ a) (hb : 0 ≤ b) (t : ℝ) :
    relativeContact (planeEntropy ν) (exp t) (angleMask w (exp t)) a b =
      ∫ u in Ico 0 a, ∫ θ in Ioo 0 (π/2), w θ *
        (capProfile (planeEntropy ν) (exp t) (u+b) θ - capProfile (planeEntropy ν) (exp t) u θ) :=
  relativeContact_profile (planeStripEntropy ν) (planeEntropy_horizontalFlip ν) (exp_pos _)
    hm hb ha

theorem retainedSlope_profile (h : Reserve p C η) (he : ε ∈ Ioc 0 η) (t : ℝ) :
    cutSlope ν (retainedMask p C ε) t = ∫ θ in Ioo 0 (π/2),
      retainedCut p ε (reserve p C ε) θ * fullProfile (planeEntropy ν) (exp t) θ :=
  cutSlope_profile ν (w := retainedCut p ε (reserve p C ε)) (h.retained he).valid t

theorem baseSlope_profile (h : Reserve p C η) (t : ℝ) :
    cutSlope ν (baseMask p) t = ∫ θ in Ioo 0 (π/2),
      min (θ ^ p) 1 * fullProfile (planeEntropy ν) (exp t) θ := by
  simpa only [powerCut, div_one, baseMask] using
    cutSlope_profile ν (w := powerCut p 1) h.base.valid t

theorem fullProfile_straight (t : ℝ) :
    (∫ θ in Ioo 0 (π/2), fullProfile (planeEntropy ν) (exp t) θ) =
      straightLog (planeEntropy ν) t :=
  fullProfile_mass (planeStripEntropy ν) (planeEntropy_horizontalFlip ν) (exp_pos _)

theorem latticeSecant_profile (hv : 0 ≤ v) (t : ℝ) :
    latticeSecant ν v t =
      (∫ u in Ico 0 v, profileRemainder (planeEntropy ν) (exp t) (fun _ => 1) u) / v := by
  rw [latticeSecant, ← armLimit_one (planeStripEntropy ν) (exp_pos _) hv]
  exact congrArg (· / v) (cutArm_profile ν unitMask hv t)

end Selection.FiniteArm

end UniqueCFT
end
