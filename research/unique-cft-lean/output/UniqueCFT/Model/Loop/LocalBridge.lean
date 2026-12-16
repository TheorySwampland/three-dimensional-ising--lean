module

public import UniqueCFT.Model.Loop.MixedFee
public import UniqueCFT.Model.Loop.BridgeOutside
public import UniqueCFT.Model.Loop.MixedUpper
public import UniqueCFT.Lattice.Planar.Mixed.Partition

/-! Turning the physical bridge estimate into a removable patch.
The exterior comparison set may be unbounded. The local observation
and its classical part live in the original fixed field. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.FixedArmLimit

open Entropy Entropy.Sweep Entropy.Pulse Entropy.Planar GNS.Spectrum
open Entropy.Sweep.Inner.Saturation Narrow Set
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a t : ℕ → ℝ}
    {R : WightmanFamily 2} {α w : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    {hR : IsWightmanReconstruction μ R} {U W V P B E T : Set ℂ}

theorem local_patch (h : FixedArmLimit hμ hR α t) (hp : PlanePartition U W V)
    (hw : Curve.Windows B P E) (cb : CurveCover (frontier B)) (cp : CurveCover (frontier P))
    (hb : B ⊆ U) (hi : P ⊆ W) (hn : B.Nonempty)
    (ho : IsOpen T) (hd : Disjoint T (B ∪ P ∪ E)) (hT : (U ∪ W) \ closure (B ∪ P) ⊆ T)
    (he : Curve.MixedExact (planeNet (completedGround hμ hR).net) (GNS.diagonal hμ hR) B P)
    (ht : Curve.Bridge (AtRadius ν t (GNS.unitContact hμ hR)) w P B E T) :
    GNS.LocalPatch hμ hR U W E := by
  have hu := h.mixed_upper_exact hw.left hw.left_bound cp hw.base hw.base_bound cb
    hw.base_left.symm he
  have hl := PlanePartition.standard hw.base hw.left cb cp hw.base_left
  have hm := GNS.measured_exact hμ hR hw.base hw.left cb cp hw.base_left he
  have ha : B ∪ P ⊆ Eᶜ := disjoint_left.mp
    (disjoint_union_left.mpr ⟨hw.base_right,hw.gap⟩)
  have hx : E ⊆ (closure (B ∪ P))ᶜ :=
    fun _ hz hh => closure_minimal ha hw.right.isClosed_compl hh hz
  exact GNS.localPatch_of_fee hμ hR hp hl hb hi hx hn hw.right_bound ho hT
    (hd.mono_right subset_union_right) hm (h.bridge_outside hw cp ho hd hu ht)

theorem local_patch_outside (h : FixedArmLimit hμ hR α t) (hp : PlanePartition U W V)
    (hw : Curve.Windows B P E) (cb : CurveCover (frontier B)) (cp : CurveCover (frontier P))
    (hb : B ⊆ U) (hi : P ⊆ W) (hn : B.Nonempty) (hj : E ⊆ V)
    (he : Curve.MixedExact (planeNet (completedGround hμ hR).net) (GNS.diagonal hμ hR) B P)
    (ht : Curve.Bridge (AtRadius ν t (GNS.unitContact hμ hR)) w P B E
      ((U ∪ W) \ closure (B ∪ P))) : GNS.LocalPatch hμ hR U W E := by
  refine h.local_patch hp hw cb cp hb hi hn ((hp.left.union hp.center).sdiff isClosed_closure)
    ?_ Subset.rfl he ht
  refine disjoint_left.mpr ?_
  rintro z ⟨hz,hz'⟩ (hbp|he')
  · exact hz' (subset_closure hbp)
  exact disjoint_left.mp (disjoint_union_left.mpr ⟨hp.left_right,hp.center_right⟩) hz (hj he')

end UniqueCFT.FixedArmLimit
end
