module

public import StressTensor.IsingIII.RealTime.Oscillation.Field.Shift
public import StressTensor.IsingIII.RealTime.Oscillation.Operator.Derivative
public import UniqueCFT.Conformal.Spectrum.Physical
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Infinitesimal translations on the full common domain. The spectrum
condition controls every generator by the Hamiltonian on each energy band.
Differentiating a complete row is legitimate in operator norm. Equality
of all rows then gives the strong commutator on the smooth domain. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.PointMatrix

open MeasureTheory Filter QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open UniqueCFT UniqueCFT.GNS.Spectrum UniqueCFT.Diamond.Domain
open UniqueCFT.Diamond.Domain.Magnetic
open Plane (Place)
open scoped InnerProductSpace Topology ContDiff SchwartzMap

variable {R : WightmanFamily 2} (P : PointMatrix R) {x : GNS.space R}

theorem project_preserves {V : OneParameterUnitaryGroup (GNS.space R)}
    (hv : ∀ s, PreservesTime (evolution R) (V.U s)) (m : ℕ) :
    PreservesTime V (project R m) :=
  fun s => Band.proj_commute (hv s) m

theorem direction_preserves (R : WightmanFamily 2) (v : Point 2) (s : ℝ) :
    PreservesTime (evolution R) ((GNS.timeGroup R v).U s) :=
  translation_preserves R (s • v)

theorem direction_mem (v : Point 2) (hx : Smooth R x) :
    x ∈ (GNS.timeGroup R v).generatorDomain := (spacetime_control R v hx.mem).1

theorem direction_bound (v : Point 2) (hx : Smooth R x) (m : ℕ) :
    ‖project R m (energy (GNS.timeGroup R v) x)‖ ≤
      speed v * ‖project R m (energy (evolution R) x)‖ := by
  have hp := project_preserves (direction_preserves R v) m
  rw [← (hp.preserves_energy (direction_mem v hx)).2, project, Band.proj_energy hx.mem]
  exact (spacetime_control R v (Band.smooth (spectrum R)
    (Band.proj_mem (evolution R) m x)).mem).2

/-- The directional generator sends the common domain into itself. -/
theorem direction_smooth (v : Point 2) (hx : Smooth R x) :
    Smooth R (energy (GNS.timeGroup R v) x) := by
  refine (Band.smooth_iff (spectrum R) _).mpr fun k => ?_
  have hs := (Band.weight_summable (spectrum R) (Band.energy_smooth hx) k).mul_left (speed v ^ 2)
  refine Summable.of_nonneg_of_le (Band.weight_nonneg _ _ _) (fun m => ?_) hs
  rw [Band.weight, Band.weight, ← mul_pow, mul_left_comm (speed v)]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (direction_bound v hx m) (by positivity)) 2

theorem field_generator (V : OneParameterUnitaryGroup (GNS.space R)) (v : Point 2)
    (f : 𝓢(Point 2, ℂ)) (hv : ∀ s, PreservesTime (evolution R) (V.U s))
    (ht : ∀ s m n z, V.U s (P.smear f m n z) =
      P.smear (f.compSubConstCLM ℂ (s • v)) m n (V.U s z))
    (hx : Smooth R x) (hxV : x ∈ V.generatorDomain)
    (hFx : P.field f x ∈ V.generatorDomain) (hDx : Smooth R (energy V x)) :
    energy V (P.field f x) =
      Complex.I⁻¹ • P.field (LineDeriv.lineDerivOp (-v) f) x + P.field f (energy V x) := by
  refine Band.eq_of_proj (spectrum R) fun m => ?_
  have hd := Oscillation.translation_energy V (P.rowCLM m) v f
    (fun s => P.row_intertwine _ _ _ (ht s) m) hxV
  rw [← ((project_preserves hv m).preserves_energy hFx).2, map_add, map_smul,
    P.field_row _ hx, P.field_row _ hx, P.field_row _ hDx]
  exact hd.2

/-- No spatial covariance assumption is needed for time differentiation. -/
theorem field_energy (f : 𝓢(Point 2, ℂ)) (hx : Smooth R x) :
    energy (evolution R) (P.field f x) =
      Complex.I⁻¹ • P.field (LineDeriv.lineDerivOp (-Diamond.time) f) x +
        P.field f (energy (evolution R) x) :=
  P.field_generator (evolution R) Diamond.time f (Band.time_time _)
    (P.smear_time f) hx hx.mem (P.smooth f hx).mem (Band.energy_smooth hx)

theorem field_direction (hP : P.Spatial) (v : Point 2) (f : 𝓢(Point 2, ℂ))
    (hx : Smooth R x) :
    energy (GNS.timeGroup R v) (P.field f x) =
      Complex.I⁻¹ • P.field (LineDeriv.lineDerivOp (-v) f) x +
        P.field f (energy (GNS.timeGroup R v) x) :=
  P.field_generator (GNS.timeGroup R v) v f (direction_preserves R v)
    (fun s => P.smear_translation hP f (s • v)) hx (direction_mem v hx)
    (direction_mem v (P.smooth f hx)) (direction_smooth v hx)

theorem field_real_direction (hP : P.Spatial) (v : Point 2) (f : 𝓢(Point 2, ℝ))
    (hx : Smooth R x) :
    energy (GNS.timeGroup R v) (P.field (Oscillation.complexify f) x) =
      Complex.I⁻¹ • P.field (Oscillation.complexify (GNS.testDerivative v f)) x +
        P.field (Oscillation.complexify f) (energy (GNS.timeGroup R v) x) := by
  rw [Oscillation.complexify_derivative]
  exact P.field_direction hP v _ hx

end StressTensor.IsingIII.RealTime.PointMatrix
end
