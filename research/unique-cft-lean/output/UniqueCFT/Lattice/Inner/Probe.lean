module

public import UniqueCFT.Entropy.Inner.Variation
public import UniqueCFT.Entropy.Inner.Drop
public import UniqueCFT.Entropy.Inner.Estimate
public import UniqueCFT.Lattice.PlaneEntropy
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Ring

/-! First variations on the actual lattice in physical coordinates.
A single physical probe is fixed while the radius or the length varies;
the area scale is the square of the magnification in both formulas. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy Entropy.Sweep Entropy.Sweep.Inner QFTModel.Ising3D MeasureTheory Set
open scoped Real Topology

namespace InnerProbe
variable (ν : CriticalState) {P : Set ℂ} {N l R s v b θ : ℝ}

/-- Probe information before subtracting the disk value. -/
def reading (P : Set ℂ) (N R s : ℝ) :=
  probeInfo (planeEntropy ν) (magnify N P) (N*R) (N*s)

/-- Conditional one-spin increment in the original plane state. -/
def density (P : Set ℂ) (N R s θ : ℝ) :=
  probeDensity (planeEntropy ν) (magnify N P) (N*R) (capPoint (N*R) (N*s) θ)

private theorem scale_integral (hN : 0 < N) (hl : l ≤ R) (f : ℝ → ℝ) :
    (∫ t in Ico (N*l) (N*R), f t) = ∫ r in Ico l R, N * f (N*r) := by
  rw [integral_const_mul, Measure.restrict_congr_set Ico_ae_eq_Ioc,
    Measure.restrict_congr_set Ico_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (mul_le_mul_of_nonneg_left hl hN.le),
    ← intervalIntegral.integral_of_le hl]
  exact (intervalIntegral.smul_integral_comp_mul_left (a := l) (b := R) f N).symm

theorem horizontal (hP : Window P) (hN : 0 < N) (hR : 0 < R) (hv : 0 ≤ v) :
    reading ν P N R v - reading ν P N R 0 =
      ∫ s in Ico 0 v, N^2 * R * ∫ θ in Ioo 0 π, Real.sin θ * density ν P N R s θ := by
  rw [reading, reading, mul_zero, probeInfo_horizontal (planeEntropy_translation ν)
    (planeEntropy_empty ν) (planeEntropy_siteBound ν) (hP.magnify hN)
    (mul_pos hN hR) (mul_nonneg hN.le hv)]
  have ht := scale_integral hN hv (fun t => ∫ θ in Ioo 0 π,
    N*R * Real.sin θ * probeDensity (planeEntropy ν) (magnify N P) (N*R)
      (capPoint (N*R) t θ))
  rw [mul_zero] at ht
  rw [ht]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only [density, mul_assoc, integral_const_mul]
  ring

theorem radial (hP : Window P) (hN : 0 < N) (hl : 0 < l) (hR : l ≤ R)
    (hs : 0 ≤ s) (hb : 0 ≤ b) (hp : P ⊆ leftArm R b) :
    (∫ r in Ico l R, N^2*r * ∫ θ in Ioo 0 π, density ν P N r s θ) ≤
      reading ν P N R s - reading ν P N l s := by
  have hi := magnify_subset_wing hN (a := -b) (b := 0) hp
  rw [mul_zero, mul_neg] at hi
  have hs' := mul_nonneg hN.le hs
  have hd := disjoint_left_tube hi (mul_nonneg hN.le hb) hs'
  have he := probeInfo_radial (planeEntropy_submodular ν) (planeEntropy_translation ν)
    (planeEntropy_empty ν) (planeEntropy_siteBound ν) (hP.magnify hN) hs'
    (mul_pos hN hl) (mul_le_mul_of_nonneg_left hR hN.le) hd
  rw [scale_integral hN hR] at he
  refine le_trans (le_of_eq ?_) he
  refine integral_congr_ae (.of_forall fun r => ?_)
  simp only [density, integral_const_mul]
  ring

/-- Enlarging the fixed probe to the entire left arm gives the
pointwise angular comparison in relative lengths. -/
theorem density_le_drop (hP : Window P) (hN : 0 < N) (hR : 0 < R) (hs : 0 ≤ s)
    (hb : 0 ≤ b) (hp : P ⊆ leftArm R (b*R)) (hθ : θ ∈ Ioo 0 π) :
    density ν P N R (s*R) θ ≤
      capDrop (planeEntropy ν) (N*R) (s+b) θ - capDrop (planeEntropy ν) (N*R) s θ := by
  have hi := magnify_subset_wing hN (a := -(b*R)) (b := 0) hp
  rw [mul_zero, mul_neg, mul_left_comm N b R] at hi
  rw [density, mul_left_comm N s R]
  exact probeDensity_le_drop (planeEntropy_submodular ν) (planeEntropy_siteBound ν)
    (hP.magnify hN) (mul_pos hN hR) hs hb hθ hi

end InnerProbe

end UniqueCFT
end
