module

public import UniqueCFT.Observation.MaskFrame
public import UniqueCFT.Conformal.Radial.Mirror
public import UniqueCFT.Conformal.Radial.MarkWardMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The orthogonal frame of a special conformal map, expressed by the
two reflections appearing when the map is factored into inversions. -/

@[expose] public section
namespace StressTensor.IsingIII.EvenCurrent

open QFTInfra.Foundation UniqueCFT UniqueCFT.Radial UniqueCFT.Observation
open QFTModel.Ising3D.QuantumFieldTheory

variable {b x : Point 2}

/-- Positivity of the denominator excludes the second inversion pole. -/
theorem kelvin_sub_ne (hx : x ≠ 0) (hb : 0 < specialDenom b x) :
    Kelvin.inv x - b ≠ 0 :=
  Mark.turn_off hx hb

/-- The two reflection matrices in pullback order give the transpose
of the frame at the source point. -/
theorem householder_localFrame (hx : x ≠ 0) (hb : 0 < specialDenom b x) :
    householder x * householder (Kelvin.inv x - b) = (localFrame b x).transpose := by
  have hp := sqLength_pos hx
  have he : sqLength (Kelvin.inv x - b) = specialDenom b x / sqLength x :=
    (eq_div_iff hp.ne').mpr ((mul_comm _ _).trans (Mark.turn_length hx b))
  rw [Matrix.ext_iff_mulVec]
  intro u
  rw [← Matrix.mulVec_mulVec, householder_mulVec, householder_mulVec,
    localFrame_transpose_mulVec, he]
  funext i
  simp only [Kelvin.inv, radius_sq, specialMap, sub_dotProduct, dotProduct_sub,
    dotProduct_smul, smul_dotProduct, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, dotProduct_comm u x, dotProduct_comm u b]
  field_simp
  simp only [specialDenom, sqLength]
  ring

end StressTensor.IsingIII.EvenCurrent
