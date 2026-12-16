module

public import UniqueCFT.Model.FiniteArm.Table
public import UniqueCFT.Model.WindowSlope
public import UniqueCFT.Model.Ray

/-! The positive-step reduction on the actual reconstructed plane.
At every convergent sequence the same vacuum and open net supply the
contact tests, the band rate and the physical table. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter Set MeasureTheory Real TopologicalSpace
open Entropy Entropy.FiniteArm Sweep PulseWord.Algebra Pulse
open Selection Selection.FiniteArm ContactTransfer GNS.Spectrum
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {φ : NormalizationTest} {μ : FieldLaw}
    {R : WightmanFamily 2} {t : ℕ → ℝ} {P : Costs} {A a b α p : ℝ} {N : ℕ}

namespace GNS

variable (hμ : IsSubsequentialScalingLimit ν φ (fun j => exp (-(t j))) μ)
    (hR : IsWightmanReconstruction μ R) (ht : Tendsto t atTop atTop)

include ht

theorem completed_net_trials :
    ∀ᵐ s : ℝ, NetTrials (GNS.vacuum R) (planeNet (completedGround hμ hR).net)
      (exp s) (fun j => exp (t j)) (fun _ => exp s) := by
  have hN := tendsto_exp_atTop.comp ht
  obtain ⟨_,hw⟩ := physical_window_trials hμ hR hμ hN (Eventually.of_forall fun j => exp_neg _)
  rw [← reconstructed_plane hμ hR] at hw
  have hv := (vacuum_information R).unit
  have hm := completed_local hμ hR
  have hf := hw.finite ν hv hN
  apply (ae_exp_iff (p := fun r => NetTrials (GNS.vacuum R)
    (planeNet (completedGround hμ hR).net) r (exp ∘ t) (fun _ => r))).mpr
  filter_upwards [ae_restrict_mem measurableSet_Ioi,ae_restrict_of_ae
    (hf.ae_regular hv hm.isotone)] with r hr he
  exact hw.net hv hf hm (completed_cover hμ hR r) he hr tendsto_const_nhds

end GNS

namespace Selection.FiniteArm

/-- Dyadic geometric tests on a single completed magnetic net. -/
def CompletedSteps (G : Geometry.Wedge.Net (GNS.space R)) (P : Costs)
    (A a b : ℝ) (N : ℕ) : Prop :=
  ∀ n ≥ N, ∃ ε, Guard (dyadic n) ε ∧
    TableStep (GNS.vacuum R) P (netContact (GNS.vacuum R) (planeNet G))
      (bandRate (GNS.vacuum R) G) (localCost (netArm (GNS.vacuum R) (planeNet G)) a b)
      A (dyadic n) ε

theorem SpatialTables.of_completed
    (hμ : IsSubsequentialScalingLimit ν φ (fun j => exp (-(t j))) μ)
    (hR : IsWightmanReconstruction μ R) (ht : Tendsto t atTop atTop)
    (h : CompletedSteps (completedGround hμ hR).net P A a b N) :
    SpatialTables.{0} P A a b N t (physicalStrip μ) := by
  refine ⟨GNS.space R,inferInstance,inferInstance,inferInstance,inferInstance,
    GNS.vacuum R,planeNet (completedGround hμ hR).net,GNS.vacuum_information R,
    GNS.completed_local hμ hR,GNS.completed_rigid hμ hR,
    Eventually.of_forall fun s => GNS.completed_cover hμ hR (exp s),
    GNS.completed_net_trials hμ hR ht,?_⟩
  rw [← GNS.reconstructed_strip hμ hR]
  exact h

theorem UniformTables.of_completed
    (h : ∀ D : ℝ, 0 < D → ∃ (P : Costs) (A a b : ℝ) (N : ℕ),
      4 ≤ A ∧ 0 < a ∧ a < b ∧
      ∀ (t : ℕ → ℝ) (μ : FieldLaw), Tendsto t atTop atTop →
        ∀ hμ : IsSubsequentialScalingLimit ν φ (fun j => exp (-(t j))) μ,
        (∀ j, baseReading ν α p (t j) ≤ D) →
        ∀ (R : WightmanFamily 2) (hR : IsWightmanReconstruction μ R),
          CompletedSteps (completedGround hμ hR).net P A a b N) :
    UniformTables.{0} ν φ α p physicalStrip := by
  intro D hD
  obtain ⟨P,A,a,b,N,hA,ha,hb,hg⟩ := h D hD
  refine ⟨P,A,a,b,N,hA,ha,hb,?_⟩
  intro t μ ht hμ hd
  obtain ⟨_,R,hR⟩ := tangent_quantum_field (ν := ν) hμ
  exact SpatialTables.of_completed (ν := ν) hμ hR.reconstruction ht
    (hg t μ ht hμ hd R hR.reconstruction)

end Selection.FiniteArm
end UniqueCFT
end
