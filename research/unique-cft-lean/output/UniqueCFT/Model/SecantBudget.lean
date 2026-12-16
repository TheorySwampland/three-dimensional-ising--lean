module

public import UniqueCFT.Model.SecantEstimate
public import UniqueCFT.Model.FiniteBudget
public import UniqueCFT.Model.RailSchedule

/-!
The same positive-length budget supplies isolated openings, vanishing
thin-window costs and all signed short-step estimates on the completed
field. These bounds precede any assertion of dilation covariance.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS

open Filter Set Real MeasureTheory Entropy Entropy.Isolated Entropy.Planar Entropy.Pulse Spectrum
open Selection Selection.FiniteArm
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {R : WightmanFamily 2} {t : ℕ → ℝ} {g : ℝ → ℝ} {α y : ℝ}

theorem costs_of_secant (hμ : IsSubsequentialScalingLimit ν p (fun n => exp (-t n)) μ)
    (hR : IsWightmanReconstruction μ R) (ht : Tendsto t atTop atTop)
    (hb : Budget α y g) (ha : α < 1/2) (hf : ∀ᵐ s, SecantBound ν t s (g s)) :
    let N := (completedGround hμ hR).net
    let Ω := GNS.vacuum R
    IsolatedCost Ω (planeNet N) ∧ ThinControl Ω (planeNet N) ∧
      ∀ {r : ℝ}, 0 < r → ∀ d : RailSchedule N Ω r,
        ∃ φ, Pulse.Short.Budget d (vacuum_information R) φ := by
  obtain ⟨hu,hw,_,hn,hs,hi⟩ := estimates_of_secant hμ hR ht hb ha hf
  refine ⟨hu,hw,fun {_} hr d => ?_⟩
  exact completed_short_budget hμ hR (completed_cuts hμ hR hu) hu hw hn hs hi hr d

end UniqueCFT.GNS
end
