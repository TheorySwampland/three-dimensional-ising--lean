module

public import UniqueCFT.Conformal.Pressure.Cover
public import UniqueCFT.Conformal.Modular.Table.RailWindow
public import UniqueCFT.Lattice.Planar.Rejoin

/-!
# Guarded rail data on the physical planar net

All compact tests and geometric rejoining follow from the open disk
identification, local split and profile kinematics. The remaining
finite-window bounds are stated as local room and separated window
conditions, before any signed charge is constructed.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure.WindowRoom

open MeasureTheory Coupling Geometry.Wedge Geometry.Pulse PulseWord.Algebra
open UniqueCFT.Modular.Inclusion Planar Metric TopologicalSpace
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SeparableSpace H] {G : Ground H} {K : Kinematics G} {C : CutData K.system}
    {μ : FieldLaw} {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {b L R : ℝ}

theorem physical (w : WindowRoom C b L) (D : Records μ)
    (hμ : IsSubsequentialScalingLimit ν p a μ)
    (e : Space globalGerm μ.toMeasure ≃ₗᵢ[ℂ] H)
    (hd : ∀ z : ℂ, ∀ r : ℝ, 0 < r →
      G.net.alg (develop (ball z r)) = represent e (D.net (ball z r)))
    (hJ : Pulse.Reflection G.net G.vacuum) (V : Pulse.RailMotion G.net G.vacuum R)
    (hΩ : ‖G.vacuum‖ = 1) :
    RailWindows G.vacuum ((D.railTests (ν := ν) (b := b) (L := L) hμ e hd C hJ).data G.locality)
      (fun n => G.net.alg (Geometry.Pulse.remote b n)) :=
  w.windows hΩ V _ (D.rail_rejoin_of_plane (ν := ν) hμ e hd C)

end UniqueCFT.Entropy.Pressure.WindowRoom
end
