module

public import StressTensor.Shear.Fusion.Basic
public import StressTensor.Joint.Fusion.Pair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Both small cubic readings fit in one Euclidean ball, uniformly over
the direction of the pair. -/

@[expose] public section
noncomputable section
namespace StressTensor.Shear.Fusion

open MeasureTheory Filter UniqueCFT.Radial UniqueCFT.Coupling QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open StressTensor.Joint

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {r : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    {D : ShellData μ} {e : Point 2}

def MagneticLaw (D : ShellData μ) : Prop := ∀ x, ShellLaw x (D.magnetic x)

theorem magnetic_local (hc : MagneticLaw D) (x : Point 2) (he : radius e = 1) (hr : 0 < r) :
    D.magnetic (x + r • e) (r / 16) ∈ localSpace μ (insideAt x (2*r)) := by
  refine localSpace_mono μ ?_ ((hc _).inside _ (r/4) (by positivity) (by linarith))
  intro y hy
  rw [Metric.mem_ball,dist_eq_norm] at hy
  refine (radius_triangle y (x+r • e) x).trans_lt ?_
  rw [add_sub_cancel_left,radius_scale hr,he,mul_one]
  linarith only [hy,hr,radius_bound (y - (x + r • e))]

theorem pair_local (hc : MagneticLaw D) (x : Point 2) (he : radius e = 1) (hr : 0 < r) :
    D.pairVector x e r ∈ localSpace μ (insideAt x (2*r)) := by
  have hm := magnetic_local hc x (show radius (-e) = 1 by simpa [radius] using he) hr
  rw [smul_neg,← sub_eq_add_neg] at hm
  have ha := mem_lpMeas_iff_aestronglyMeasurable.mp (magnetic_local hc x he hr)
  have hb := mem_lpMeas_iff_aestronglyMeasurable.mp hm
  exact mem_lpMeas_iff_aestronglyMeasurable.mpr ((ha.mul hb).congr
    (D.pair_identify (r := r) x e (fun q => (hc q).bound _ (by positivity))).symm)

theorem supported (hc : MagneticLaw D) (x : Point 2) (he : radius e = 1) (hr : 0 < r) :
    shiftLp hμ (-x) (D.pairVector x e r) ∈ localSpace μ (inside (2*r)) := by
  refine localSpace_mono μ ?_ (shiftLp_local hμ (-x) (pair_local hc x he hr))
  rintro _ ⟨y,hy,rfl⟩
  change radius (y + -x) < 2*r
  rw [← sub_eq_add_neg]
  exact hy

end StressTensor.Shear.Fusion
end
