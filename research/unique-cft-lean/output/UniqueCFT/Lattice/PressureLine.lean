module

public import UniqueCFT.Entropy.Pulse.Short.Lower
public import UniqueCFT.Lattice.PressureExterior
public import UniqueCFT.Lattice.Strip.Window.Reading
public import UniqueCFT.Lattice.Strip.Lower.Long
import Mathlib.Tactic.Positivity

/-! The straight-line lower comparison in any vacuum representation
of a magnetic tangent. Both the strip reading and the exterior upper
bound are obtained from the same lattice realization. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Short

open Geometry.Wedge Geometry.Pulse PulseWord.Algebra
open Filter Set
open scoped ENNReal Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {N : Net H} {R : ℝ}

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Planar StripWindow
open Coupling (globalGerm)

variable [TopologicalSpace.SeparableSpace H]
    {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (r : UniqueCFT.Transfer.Realization ν p a μ)
    (D : Records μ) (e : Space globalGerm μ.toMeasure ≃ₗᵢ[ℂ] H)
    (he : e (Planar.vacuum globalGerm μ.toMeasure) = Ω)
    (hN : ∀ z : ℂ, ∀ t : ℝ, 0 < t →
      N.alg (develop (Metric.ball z t)) = represent e (D.net (Metric.ball z t)))

include r D e he hN in
theorem line_of_realization (s : RailSchedule N Ω R) (v : Vacuum Ω)
    (hR : 0 < R) (hb : Boosts Ω N) :
    Line s v (Sweep.canonicalRate (reading Ω (planeNet N)) (2*R)) := by
  obtain ⟨C, hc, hu⟩ := exists_exterior_bound r D e he hN
  have hl := D.plane_local (ν := ν) r.limit e hN
  have ht := D.plane_rigid (ν := ν) r.limit e hN he
  apply line_of_long_strip s v hR hl ht hb hc hu
  let K := fun n => (a n)⁻¹
  have hK : Tendsto K atTop atTop := tendsto_inv_nhdsGT_zero.comp
    (tendsto_nhdsWithin_iff.mpr ⟨r.limit.1.2, Eventually.of_forall r.limit.1.1⟩)
  have hp := physical_trials (ν := ν) D r.limit hK (.of_forall fun _ => (inv_inv _).symm)
  have hw : Trials Ω (planeNet N) K := by
    apply hp.transport e he
    intro U ho
    rw [D.represent_planeNet_eq (ν := ν) r.limit e hN, Function.comp_apply, D.openNet_eq ho]
  exact longStrip_of_fixed ν hK (show 0 < 2*R by positivity)
    (hw.fixedRectangles ν (Matched.refl hK) (Rigid.values ht v.unit))

include D e he hN in
theorem line_of_limit (hμ : IsSubsequentialScalingLimit ν p a μ)
    (s : RailSchedule N Ω R) (v : Vacuum Ω) (hR : 0 < R) (hb : Boosts Ω N) :
    Line s v (Sweep.canonicalRate (reading Ω (planeNet N)) (2*R)) := by
  obtain ⟨_, _, ⟨x⟩⟩ := UniqueCFT.Transfer.exists_realization hμ
  exact line_of_realization x D e he hN s v hR hb

end UniqueCFT.Entropy.Pulse.Short
end
