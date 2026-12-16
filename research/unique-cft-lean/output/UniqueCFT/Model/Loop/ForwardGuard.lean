module

public import UniqueCFT.Model.Loop.ForwardGuardChannel
public import UniqueCFT.Lattice.Roll.ForwardGuardBridge

/-! Pure duality of either whole annular wing. The finite charge
needed to delete the opposite half comes from reusing the original
two actual terminal contacts, with no further aperture selection. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Roll.Twin

open Set Metric Narrow Entropy Entropy.Sweep Entropy.Pulse GNS.Spectrum Inner.Saturation
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {a t : ℕ → ℝ} {R : WightmanFamily 2} {α η ρ c : ℝ} {U V : Set ℂ}
    {hμ : IsSubsequentialScalingLimit ν p a μ} {hR : IsWightmanReconstruction μ R}

theorem guard_exact (q : Twin η ρ U V) (h : FixedArmLimit hμ hR α t)
    (ha : AtRadius ν t (GNS.unitContact hμ hR) ρ) (hc : 0 < c)
    (hu : IsOpen U) (hv : IsOpen V)
    (cu : CurveCover (frontier U)) (cv : CurveCover (frontier V))
    (hp : Prepared (planeNet (completedGround hμ hR).net) η c ρ)
    (hb : Curve.Exact (planeNet (completedGround hμ hR).net) (guardBase η ρ true))
    (he : Curve.ExactUnions (planeNet (completedGround hμ hR).net) (ball 0 1) U V)
    (i : Bool) :
    Curve.Exact (planeNet (completedGround hμ hR).net)
      (q.rail.gate.inner.joint ∪ q.rail.gate.inner.wing i) := by
  have hg : Curve.Exact (planeNet (completedGround hμ hR).net) (guardBase η ρ i) := by
    cases i
    · exact hp.side
    exact hb
  have hf : CurveCover (frontier (outer U V i)) := by
    cases i
    · exact cu
    exact cv
  obtain ⟨h₁,h₂⟩ := q.both_exact hu hv (q.channel_exact hc hu hv hp he) i
  have hw := q.guard_windows hu hv i
  have hd := h.bridge_fee hw hg (q.guard_bridge hu hv ha i)
  have hs := GNS.exact_union_of_frontier hμ hR hw isOpen_empty (empty_subset _) hf
    h₁ h₂ (by rwa [union_empty]) hd
  rw [union_empty] at hs
  have ho : IsOpen (q.rail.gate.inner.joint ∪ q.rail.gate.inner.wing i) := by
    rw [q.inner_joint]
    exact (joint_open _ _).union isOpen_interior
  exact GNS.exact_fill hμ hR ho (hw.base.union hw.right) (q.guard_in i) hs
    (q.guard_seam hu hv i)

end UniqueCFT.Geometry.Roll.Twin
end
