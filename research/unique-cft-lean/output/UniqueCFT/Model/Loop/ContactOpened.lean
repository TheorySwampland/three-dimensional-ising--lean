module

public import UniqueCFT.Model.Loop.ContactPuncture
public import UniqueCFT.Model.Loop.ContactEdge
public import UniqueCFT.Model.Loop.Outer
public import UniqueCFT.Lattice.Loop.ContactExcavate

/-!
Duality at the central channel and all four exterior configurations
after its removal. The channels on opposite rays are removed one at a
time. Their closures are disjoint from the free wings.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop.Board

open Set Metric Curve Bornology GNS.Spectrum Pulse
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {a t : ℕ → ℝ} {R : WightmanFamily 2} {α : ℝ}
    {hμ : IsSubsequentialScalingLimit ν p a μ} {hR : IsWightmanReconstruction μ R}
    {X Y A : Set ℂ} {o : Bool}
    (b : Board) (h : FixedArmLimit hμ hR α t)

private theorem union_outside (hd : Disjoint Y X) : (A \ X) ∪ Y = (A ∪ Y) \ X := by
  ext z
  simp only [mem_union,mem_sdiff]
  exact ⟨fun hz => hz.elim (fun hh => ⟨Or.inl hh.1,hh.2⟩)
    (fun he => ⟨Or.inr he,disjoint_left.mp hd he⟩),
    fun hz => hz.1.imp_left (fun he => ⟨he,hz.2⟩)⟩

include h

theorem channel_regular (ho : b.active o) :
    OuterRegular (planeNet (completedGround hμ hR).net) (b.channel o) :=
  h.outer_inset (b.channel_open o) (b.channel_bound ho) ⟨_,b.anchor_mem o⟩
    (b.channel_inset o)

theorem channels_regular :
    OuterRegular (planeNet (completedGround hμ hR).net) b.channels := by
  have hv := b.channel_regular h (o := false) (Or.inr rfl)
  rw [channels]
  split
  · next he =>
      exact hv.union (b.channel_regular h (o := true) (Or.inl he))
        (GNS.completed_local hμ hR).isotone b.channel_gap
  exact hv

theorem hole_exact : Exact (planeNet (completedGround hμ hR).net) b.tightRail.gate.inner.hole := by
  change (planeNet (completedGround hμ hR).net (closure (interior b.hole))ᶜ).commutant ≤
    planeNet (completedGround hμ hR).net (interior b.hole)
  rw [← b.channels_eq]
  exact (GNS.outer_exact (b.channels_regular h)).trans
    ((GNS.completed_local hμ hR).isotone b.channels_sub)

theorem cutout (ho : IsOpen A) (hb : IsBounded A) (hi : b.E ⊆ A)
    (he : Exact (planeNet (completedGround hμ hR).net) A) :
    Exact (planeNet (completedGround hμ hR).net) (A \ closure (interior b.hole)) := by
  have ha : b.active false := Or.inr rfl
  have hv := h.exact_cutout ho hb he (b.channel_open false) (b.channel_cover ha)
    ((b.channel_inside ha).trans hi) (b.channel_inset false)
  rw [← b.channels_eq,channels]
  split
  · next hn =>
      have hc : b.active true := Or.inl hn
      rw [closure_union,← sdiff_sdiff]
      exact h.exact_cutout (ho.sdiff isClosed_closure) (hb.subset sdiff_subset) hv
        (b.channel_open true) (b.channel_cover hc)
        (fun _ hz => ⟨hi (b.channel_inside hc hz),disjoint_left.mp b.channel_gap.symm hz⟩)
        (b.channel_inset true)
  exact hv

theorem opened_exact (hw : Windows b.E b.U b.V)
    (he : ExactUnions (planeNet (completedGround hμ hR).net) b.E b.U b.V) :
    ExactUnions (planeNet (completedGround hμ hR).net)
      (b.tightRail.gate.inner.openedBase (interior b.E)) (interior b.U) (interior b.V) := by
  have hi := (closure_mono (interior_subset (s := b.hole))).trans b.hole_closure
  have h₁ := b.left.mono_right hi
  have h₂ := b.right.mono_right hi
  rw [hw.base.interior_eq,hw.left.interior_eq,hw.right.interior_eq]
  change ExactUnions _ (b.E \ closure (interior b.hole)) b.U b.V
  refine ⟨b.cutout h hw.base hw.base_bound Subset.rfl he.base,?_,?_,?_⟩
  · rw [union_outside h₁]
    exact b.cutout h (hw.base.union hw.left) (hw.base_bound.union hw.left_bound)
      subset_union_left he.left
  · rw [union_outside h₂]
    exact b.cutout h (hw.base.union hw.right) (hw.base_bound.union hw.right_bound)
      subset_union_left he.right
  rw [union_outside h₁,union_outside h₂]
  exact b.cutout h ((hw.base.union hw.left).union hw.right)
    ((hw.base_bound.union hw.left_bound).union hw.right_bound)
    (subset_union_left.trans subset_union_left) he.full

theorem opening_dual (hw : Windows b.E b.U b.V) (hr : b.tightRail.gate.Regions)
    (he : ExactUnions (planeNet (completedGround hμ hR).net) b.E b.U b.V) :
    Gate.OpeningDual (planeNet (completedGround hμ hR).net) b.tightRail.gate.inner
      (interior b.E) (interior b.U) (interior b.V) := by
  refine ⟨b.tight_valid.open_wing,b.tight_valid.inlet_direct hr hw.base hw.left,
    b.tight_valid.outlet_direct hr hw.base hw.right,b.hole_exact h,b.opened_exact h hw he,?_⟩
  rwa [hw.base.interior_eq,hw.left.interior_eq,hw.right.interior_eq]

end UniqueCFT.Entropy.Sweep.ArcLoop.Board
end
