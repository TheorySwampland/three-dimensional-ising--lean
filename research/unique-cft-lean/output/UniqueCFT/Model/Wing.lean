module

public import UniqueCFT.Model.Cut
public import UniqueCFT.Entropy.Sector.Wing
public import UniqueCFT.Lattice.Planar.Spacelike

/-! Every trimmed wing used in the four-corner experiment admits
compact interior matrix tests on the actual magnetic net. The same
result applies to any open window of a strict spacelike slice. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS

open Entropy.Planar Entropy.Pulse Entropy.PulseWord.Algebra Spectrum
open Geometry.Wedge Geometry.Pulse Geometry.Sector Geometry.Sector.Wing
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R)

theorem slice_tests (f : Slice) {U : Set Point} (ho : IsOpen U) :
    Nonempty (CompactTests (completedGround hμ hR).net (dev f U)) := by
  let D := canonical (ν := ν) hμ
  exact D.compactTests_of_slice (ν := ν) (S := (completedKinematics hμ hR).system)
    hμ (Wick.orientedPlane hμ hR) (represented_disk hμ hR D)
    (completed_covariant hμ hR) (completedGround hμ hR).locality
    (open_dev f ho) f (fun _ hx _ hy => causal_dev hx hy)

theorem arm_approximable (r : ℝ) (f : Slice) {F : Profile} (hf : Fits 1 1 0 F) (i : Bool) :
    Approximable (armAlg (completedGround hμ hR).net r f F i) := by
  obtain ⟨t⟩ := slice_tests hμ hR f (open_side r hf.continuous i)
  exact ⟨t.seq, t.matrices⟩

end UniqueCFT.GNS
end
