module

public import UniqueCFT.Model.Loop.Dual
public import UniqueCFT.Lattice.Loop.ContactRing

/-! The annular term in an actual loop experiment along a quiet approach.
Its two bounding algebras are transported by the same spatial unitary,
including the full commutant of the outer disk algebra. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop

open Planar Pulse PulseWord.Algebra GNS.Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Filter Real Metric Set
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a t : ℕ → ℝ}
    {R' : WightmanFamily 2} {α R r : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    {hR : IsWightmanReconstruction μ R'} (h : FixedArmLimit hμ hR α t)

theorem ringInfo_antitone (_h : FixedArmLimit hμ hR α t) :
    AntitoneOn (ringInfo (GNS.vacuum R') (planeNet (completedGround hμ hR).net))
      (Ioo 0 (2/3)) := by
  exact (ringInfo_mono (GNS.vacuum_information R').unit
    (GNS.completed_local hμ hR).isotone (GNS.completed_exterior_finite hμ hR)).mono
      (fun _ hx => hx.1)

include h in
theorem sampledRing_limit (hR' : 0 < R) (hr : 0 < r)
    (hq : r/(R+r) ∈ Ioo (0:ℝ) (2/3))
    (hc : ContinuousWithinAt
      (ringInfo (GNS.vacuum R') (planeNet (completedGround hμ hR).net))
      (Ioo 0 (2/3)) (r/(R+r))) :
    Tendsto (fun j => sampledRing (planeEntropy ν) (exp (t j)) R r) atTop
      (𝓝 (ringInfo (GNS.vacuum R') (planeNet (completedGround hμ hR).net) (r/(R+r)))) := by
  let D := canonical (ν := ν) hμ
  obtain ⟨_,hs⟩ := h.scale
  refine ring_limit D h.field (tendsto_exp_atTop.comp h.late)
    (.of_forall fun j => exp_neg (t j)) (fun _ => exp_pos _) hR' hr hq ?_ hc
  intro x
  rw [ringInfo_eq (GNS.vacuum_information R').unit (GNS.reconstructed_scale hμ hR hs)
    (add_pos hR' hr),GNS.reconstructed_plane hμ hR,GNS.physicalPlane_eq hμ hR D,
    Function.comp_apply,Function.comp_apply,D.openNet_eq isOpen_ball,D.openNet_eq isOpen_ball,
    represent_commutant,← Wick.orientedPlane_vacuum hμ hR,mutualInfo_represent _ (norm_vacuum _ _)]

end UniqueCFT.Entropy.Sweep.ArcLoop
end
