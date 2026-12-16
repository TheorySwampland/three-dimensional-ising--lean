module

public import UniqueCFT.Lattice.PressureLine
public import UniqueCFT.Conformal.Modular.Inclusion.Kinematics

/-! The straight-line comparison for the reconstructed spacetime net.
Its only frame input is ordinary boost covariance with fixed vacuum. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Short

open Geometry.Wedge Geometry.Pulse PulseWord.Algebra
open Filter Set
open scoped ENNReal Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {N : Net H} {R : ℝ}

open UniqueCFT.Modular.Inclusion
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Planar StripWindow
open Coupling (globalGerm)

variable {G : Ground H}

theorem boosts (K : Kinematics G) : Boosts G.vacuum G.net := by
  intro r hr
  refine ⟨boostAt G.vacuum (G.net.cut 0) r, ?_, K.boost_image r hr⟩
  rw [boostAt_eq G.base]
  exact UniqueCFT.Modular.unitary_vacuum G.base.1 G.base.2 _

variable [TopologicalSpace.SeparableSpace H]
    {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}

theorem line (K : Kinematics G) (hμ : IsSubsequentialScalingLimit ν p a μ)
    (D : Records μ) (e : Space globalGerm μ.toMeasure ≃ₗᵢ[ℂ] H)
    (he : e (Planar.vacuum globalGerm μ.toMeasure) = G.vacuum)
    (hN : ∀ z : ℂ, ∀ t : ℝ, 0 < t →
      G.net.alg (develop (Metric.ball z t)) = represent e (D.net (Metric.ball z t)))
    (s : RailSchedule G.net G.vacuum R) (v : Vacuum G.vacuum) (hR : 0 < R) :
    Line s v (Sweep.canonicalRate (reading G.vacuum (planeNet G.net)) (2*R)) :=
  line_of_limit D e he hN hμ s v hR (boosts K)

end UniqueCFT.Entropy.Pulse.Short
end
