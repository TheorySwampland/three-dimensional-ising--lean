module

public import UniqueCFT.Geometry.Sector.Wing
public import UniqueCFT.Conformal.Sector.Frame
public import UniqueCFT.Model.Ray
public import UniqueCFT.Entropy.Planar.Development
import Mathlib.Tactic.Ring

/-! The half-turn and translation of the two physical wings preserve
the vacuum on the completed net. Disk tests are supplied by the
planar development of the actual field. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS

open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Geometry.Wedge Geometry.Sector Geometry.Pulse Entropy.Pulse Spectrum Set
open UniqueCFT.Modular.Sector

theorem opening_shift (r : ℝ) (V : Set Point) :
    shifted (r,0,-r) (frame 0 '' V) = Wing.turn r '' V := by
  have he (p : Point) : Wing.turn r p + (r,0,-r) = frame 0 p := by
    ext <;> simp [Wing.turn,frame_apply,halfTurn,weylMove,nullMove] <;> ring
  ext p
  constructor
  · rintro ⟨y,hy,hy'⟩
    exact ⟨y,hy,add_right_cancel ((he y).trans hy')⟩
  · rintro ⟨y,hy,rfl⟩
    exact ⟨y,hy,(he y).symm⟩

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R)

theorem completed_openingTurn (r : ℝ) :
    let G := completedGround hμ hR
    ∃ u : Motion (space R), u G.vacuum = G.vacuum ∧
      ∀ V, IsOpen V → conjugate u (G.net.alg V) = G.net.alg (Wing.turn r '' V) := by
  refine ⟨translationUnitary R (r • Diamond.time) * frameMotion R 0,?_,?_⟩
  · change translationUnitary R _ (frameMotion R 0 (vacuum R)) = vacuum R
    rw [frame_vacuum,translationUnitary_vacuum]
  intro V _
  have ht : -Diamond.nullFrame (r • Diamond.time) = (r,0,-r) := by
    ext <;> simp [Diamond.nullFrame,Diamond.time,ofSpaceTime]
  rw [conjugate_mul,frame_region hμ hR,Diamond.conjugate_net R (completed_covariant hμ hR),
    ht,opening_shift]

theorem completed_disk_tests (r : ℝ) :
    Nonempty (CompactTests (completedGround hμ hR).net (disk r)) :=
  compactTests_disk (completed_local hμ hR) r

end UniqueCFT.GNS
end
