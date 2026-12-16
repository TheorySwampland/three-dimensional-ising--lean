module

public import UniqueCFT.Model.Loop.Large
public import UniqueCFT.Model.Loop.BentContact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Every open pair separated by a transverse gap is obtained by
restricting a pair of large envelopes on the same physical sequence. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.FixedArmLimit

open Geometry.Collar.Band Entropy Entropy.Sweep Entropy.Pulse GNS.Spectrum Metric Real
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a t : ℕ → ℝ}
    {R : WightmanFamily 2} {α : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    {hR : IsWightmanReconstruction μ R}

theorem unit_of_large (h : FixedArmLimit hμ hR α t)
    (hl : ∀ {x u ξ : ℝ}, Sector x u → 0 < ξ → ξ ≤ u/4 →
      Curve.Transfers (planeEntropy ν) (exp ∘ t) (GNS.vacuum R)
        (planeNet (completedGround hμ hR).net) (ball 0 1)
          (large 1 x u ξ false) (large 1 x u ξ true)) :
    GNS.UnitAcross hμ hR t := by
  intro x u ρ A B hg hρ ha hw hc hd he
  let ξ := min (u/4) (ρ/40)
  have hu := hg.vertical
  have hξ : 0 < ξ := by unfold ξ; positivity
  have hs : ξ ≤ u/4 := min_le_left _ _
  have ht : 40*ξ*1 ≤ ρ := by linarith only [show ξ ≤ ρ/40 from min_le_right _ _]
  obtain ⟨hi,hj⟩ := ha.large_subset one_pos hρ hw.left hw.right hξ ht
  exact h.subcontact (large_windows x u one_pos hξ) (hl hg hξ hs)
    hw.left hw.right hi hj hc hd he.base he.left he.right

end UniqueCFT.FixedArmLimit
end
