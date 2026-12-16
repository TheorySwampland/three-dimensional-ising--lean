module

public import UniqueCFT.Model.Loop.ForwardOpening
public import UniqueCFT.Lattice.Roll.ForwardGuard
import Mathlib.Tactic.Linarith

/-! Only a countable set of additional aperture radii must be avoided
to obtain exact duality on the second annular base. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS

open Set Metric Real Entropy Entropy.Sweep Entropy.Pulse Spectrum Geometry.Roll
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {a : ℕ → ℝ} {R : WightmanFamily 2} {Δ η c : ℝ}

theorem countable_guardBase (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R) (hs : IsScaleCovariant μ Δ)
    (hη : |η| ≤ 1/8) (hc : 0 < c) (ht : 2*c ≤ 1/32) :
    {ρ ∈ Ioo c (2*c) | ¬ Curve.Exact (planeNet (completedGround hμ hR).net)
      (Twin.guardBase η ρ true)}.Countable := by
  have hr {ρ : ℝ} (hρ : ρ ∈ Icc c (2*c)) : ρ ∈ Ioc 0 (1/32) :=
    ⟨hc.trans_le hρ.1,hρ.2.trans ht⟩
  exact countable_exact_scaled hμ hR hs (U := fun ρ => Twin.guardBase η ρ true)
    (f := Twin.zoom) (show c < 2*c by linarith only [hc])
    (fun _ hh => Twin.zoom_pos (hr hh).1) (fun _ _ => Twin.guardBase_open _ _ _)
    (fun _ hh => isBounded_ball.subset (Twin.guardBase_inside (hr hh)))
    (fun _ _ => Twin.guardBase_curve hη _ _)
    (fun _ hh _ hk hl _ hz => Twin.guardBase_strict hη (hr hh).1 (hr hk) hl hz)

end UniqueCFT.GNS
end
