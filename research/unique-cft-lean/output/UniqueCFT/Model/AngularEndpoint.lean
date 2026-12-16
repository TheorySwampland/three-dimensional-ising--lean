module

public import UniqueCFT.Model.AngularPlane
public import UniqueCFT.Model.HereditaryLimit
public import UniqueCFT.Model.Loop.Join.Physical
public import UniqueCFT.Model.Loop.Repair.Warp
public import UniqueCFT.Model.Loop.Splice.Warp
public import UniqueCFT.Model.Loop.Splice.Inward.Transfer
import Mathlib.Tactic.Linarith

/-!
# Endpoint readings for the same critical plane

Choose the angular table before the tangent. Both endpoint sequences
use the fixed law provided by equality in this table. The two signed
contacts are estimated with the same aperture multipliers.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Set MeasureTheory Filter Real Selection Selection.FiniteArm Selection.Loop
open Entropy.Sweep QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest}

theorem plane_endpoint (ν : CriticalState) (p : NormalizationTest)
    :
    ∃ s : AngularSelection ν, FixedOn p (s.equality p) ∧
      ∃ Q : AngularProbe s.P ℝ, Q.Tight ∧ Q.Comparison (magneticOrbit ν p) s.T s.Z := by
  obtain ⟨P,⟨x⟩⟩ := plane_angular_parameter ν
  have hs := physical_stages ν p
  obtain ⟨h,he⟩ := x.input p
  have hv : Reserve P.p h.reserve P.η := he.symm ▸ x.reserve
  obtain ⟨δ,L,hδ,hL,hl⟩ := x.loss
  have hb : PolygonLoss ν P.α P.p h.reserve P.η δ L := he.symm ▸ hl
  have hA : AngularProbe.ArmBudget ν P h.reserve :=
    he.symm ▸ x.budget.arms x.far hl hδ hL.le
  have ha : P.α < 1/2 := by linarith only [x.time]
  obtain ⟨s,hp,hz⟩ := h.selection x.law x.density
  subst P
  have hf := h.fixed_on ha hv hδ hL.le hb hs s.T
  obtain ⟨Q,hq⟩ := AngularProbe.exists_tight s.P x.first x.last
  refine ⟨s,hf,Q,hq,?_⟩
  have hw := s.work
  rw [hz] at hw ⊢
  refine h.endpoint_comparison hv x.budget.power hA hq.localRadii hq.innerSupport hw hf
    (fun _ hm => (h.equality_fixed ha hv hδ hL.le hb hs hm).2)
    (EndpointTransfer.of_lower x.loop hq hA hw ?_)
  intro μ a t R hμ hR f
  exact f.lower_of_exchange x.loop hq (fun _ hη =>
    f.warp_estimate s.P.kernel (FixedArmLimit.inward_family hμ hR s.P.kernel) hη)

/-- The fixed equality states and the actual potential differencing
bound refer to a single sample table. -/
theorem plane_difference (ν : CriticalState) (p : NormalizationTest) :
    ∃ s : AngularSelection ν, FixedOn p (s.equality p) ∧
      EndpointDifference (magneticOrbit ν p) s.P.table s.T motionWindow := by
  obtain ⟨s,hf,Q,_,he⟩ := plane_endpoint ν p
  exact ⟨s,hf,(s.loops Q he).difference⟩

theorem unique_cft_of_hereditary
    (hr : ∀ G ⊆ clusterSet (magneticOrbit ν p), StableOn (magneticOrbit ν p) G →
      HereditaryRigidity (magneticOrbit ν p) G) :
    HasUniqueCFTLimit ν := by
  obtain ⟨s,hf,Q,_,he⟩ := plane_endpoint ν p
  have hl := hr _ equalitySet_subset_clusterSet (hf.stable equalitySet_subset_clusterSet)
  exact s.hereditary_cft Q hf hl he

end UniqueCFT
end
