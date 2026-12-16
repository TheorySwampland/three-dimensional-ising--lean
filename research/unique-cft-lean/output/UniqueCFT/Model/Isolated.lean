module

public import UniqueCFT.Model.IsolatedBudget
public import UniqueCFT.Model.PhysicalIsolated
public import UniqueCFT.Model.ThinWindow
public import UniqueCFT.Lattice.Isolated.Transfer

/-!
# Isolated cap costs for a balanced magnetic tangent

The finite lattice deletion estimate supplies the quantitative bound
on the actual record net. The same bound holds on the reconstructed
net. Both the fixed-window estimate and the thin-window limit follow
from this one choice of the strip constant.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.BalancedTangent

open Entropy Entropy.Pulse Entropy.Planar Entropy.Isolated GNS.Spectrum MeasureTheory Set Real
open Coupling (globalGerm)
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {α : ℝ} {μ : FieldLaw}
    {t : ℕ → ℝ} {y x C : ℝ} {R : WightmanFamily 2}

theorem isolated (h : BalancedTangent ν p α t μ y x) (D : Records μ)
    (hα : 0 < α) (ha : α < 1/2) (hc : Isolated.StripConstant ν C) :
    ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)),
      BoundAt (Planar.vacuum globalGerm μ.toMeasure) D.net (radiusFee ν t C) r :=
  h.isolated_of_tail D hα ha hc
    (Isolated.smallTail_open ν (tendsto_exp_atTop.comp h.late))

theorem reconstructed_isolated (h : BalancedTangent ν p α t μ y x)
    (hR : IsWightmanReconstruction μ R) (hα : 0 < α) (ha : α < 1/2)
    (hc : Isolated.StripConstant ν C) :
    ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)),
      BoundAt (GNS.vacuum R) (planeNet (completedGround h.field hR).net) (radiusFee ν t C) r :=
  let D := canonical (ν := ν) h.field
  GNS.reconstructed_isolated_ae h.field hR D (h.isolated D hα ha hc)

theorem exists_isolated (h : BalancedTangent ν p α t μ y x)
    (hR : IsWightmanReconstruction μ R) (hα : 0 < α) (ha : α < 1/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)),
      BoundAt (GNS.vacuum R) (planeNet (completedGround h.field hR).net) (radiusFee ν t C) r := by
  obtain ⟨C,hc⟩ := Isolated.exists_strip_constant ν
  exact ⟨C,hc.1,h.reconstructed_isolated hR hα ha hc⟩

theorem isolated_cost (h : BalancedTangent ν p α t μ y x)
    (hR : IsWightmanReconstruction μ R) (hα : 0 < α) (ha : α < 1/2) :
    IsolatedCost (GNS.vacuum R) (planeNet (completedGround h.field hR).net) := by
  obtain ⟨_,_,hb⟩ := h.exists_isolated hR hα ha
  exact isolatedCost_of_ae hb

theorem thin_control (h : BalancedTangent ν p α t μ y x)
    (hR : IsWightmanReconstruction μ R) (hα : 0 < α) (ha : α < 1/2) :
    ThinControl (GNS.vacuum R) (planeNet (completedGround h.field hR).net) := by
  obtain ⟨_,_,hb⟩ := h.exists_isolated hR hα ha
  exact h.thinControl hα ha hb

end UniqueCFT.BalancedTangent
end
