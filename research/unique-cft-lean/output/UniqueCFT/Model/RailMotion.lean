module

public import UniqueCFT.Conformal.Spectrum.RailAction
public import UniqueCFT.Conformal.Spectrum.CompletedGround
public import UniqueCFT.Conformal.Modular.Table.Translation
public import UniqueCFT.Entropy.Pulse.FrameMotion
import Mathlib.Tactic.Ring

/-! The rail frame of the trial rows is implemented by a physical
parity followed by spatial translation. Both act on the same additive
completion and fix its vacuum. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS

open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Geometry.Wedge Geometry.Pulse Spectrum Modular.Bisognano

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R)

theorem completed_parity (S : Set Point) :
    conjugate (RailParity.unitary hR) ((completedGround hμ hR).net.alg S) =
      (completedGround hμ hR).net.alg (railFrame 0 '' S) :=
  Completion.conjugate_net (N := (ground hμ hR).net) (e := railEquiv 0)
    (fun p q => (spacelike_railFrame 0 p q).symm) (fun U _ => RailParity.image hR U) S

def completed_rail_motion (r : ℝ) :
    Entropy.Pulse.RailMotion (completedGround hμ hR).net (vacuum R) r where
  op := Modular.Table.translation (Diamond.wedgeTranslation R) (r,0,r) * RailParity.unitary hR
  fixes := by
    rw [LinearIsometryEquiv.coe_mul,Function.comp_apply,RailParity.vacuum_fixed]
    exact translation_vacuum R (Diamond.nullFrame.symm (r,0,r))
  image S _ := by
    rw [conjugate_mul,completed_parity,Modular.Table.translate_eq (completed_covariant hμ hR),
      Set.image_image]
    have he (p : Point) : railFrame 0 p + (r,0,r) = railFrame r p := by
      ext <;> simp [railFrame] <;> ring
    simp only [he]

end UniqueCFT.GNS
end
