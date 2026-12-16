module

public import UniqueCFT.Model.ShortBudget
public import UniqueCFT.Conformal.Pressure.Budget.LocalChange

/-! The local fee estimate with the two unchanged arms allowed in
the test. The geometric containment is specific to their placement. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Geometry.Wedge Entropy Entropy.Pulse Entropy.Pressure.Budget GNS.Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {α : ℝ} {μ : FieldLaw}
    {t mesh : ℕ → ℝ} {y x : ℝ} {R : WightmanFamily 2}

theorem GNS.completed_local_test (hμ : IsSubsequentialScalingLimit ν p mesh μ)
    (hR : IsWightmanReconstruction μ R) (D : CutData (completedKinematics hμ hR).system)
    (hc : IsolatedCost (GNS.vacuum R) (planeNet (completedGround hμ hR).net))
    (ht : ThinControl (GNS.vacuum R) (planeNet (completedGround hμ hR).net)) (a : ℝ) :
    LocalTest (completedGround hμ hR) a := by
  have hr : RemoteUpper (completedGround hμ hR) :=
    fun hg hf => GNS.completed_upper_rectangle hμ hR D ht hg hf
  intro L ρ s b i q
  exact hr.localTest D (GNS.vacuum_information R) (GNS.completed_local hμ hR)
    (GNS.completed_horizontal hμ hR) hc q

theorem BalancedTangent.local_test (h : BalancedTangent ν p α t μ y x)
    (hR : IsWightmanReconstruction μ R) (hα : 0 < α) (ha : α < 1/2) (a : ℝ) :
    LocalTest (completedGround h.field hR) a := by
  intro L ρ s b i q
  exact GNS.completed_local_test h.field hR (h.cuts hR hα ha)
    (h.isolated_cost hR hα ha) (h.thin_control hR hα ha) a q

end UniqueCFT
end
