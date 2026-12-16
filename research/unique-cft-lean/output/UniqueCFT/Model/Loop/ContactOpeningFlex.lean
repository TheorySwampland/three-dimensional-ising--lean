module

public import UniqueCFT.Lattice.Loop.ContactLane
public import UniqueCFT.Model.Loop.ContactCentral
public import UniqueCFT.Model.Loop.GateOpening

/-!
All unmeasured conditions for a first-round gate hold at every
admissible transverse width, whenever the original four unions are
exact. The classical covers may thus be chosen after this width.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop.Board

open Set Metric Curve LineCut Bornology GNS.Spectrum Pulse
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {a t : ℕ → ℝ} {R : WightmanFamily 2} {α x y c : ℝ}
    {hμ : IsSubsequentialScalingLimit ν p a μ} {hR : IsWightmanReconstruction μ R}
    {A : Set ℂ} (b : Board) (h : FixedArmLimit hμ hR α t)
    (hc : 0 < c)

include h hc

theorem lane_exact : Exact (planeNet (completedGround hμ hR).net) (interior (b.trimmed c).hole) := by
  have hw {o} (ho : b.active o) := h.outer_inset (b.lane_open c o) (b.lane_bound c ho)
    (b.lane_inhabited hc o) (b.lane_inset hc o)
  have he : OuterRegular (planeNet (completedGround hμ hR).net) (b.lanes c) := by
    rw [lanes]
    split
    · next ht =>
        exact (hw (o := false) (Or.inr rfl)).union (hw (o := true) (Or.inl ht))
          (GNS.completed_local hμ hR).isotone (b.lane_gap c)
    exact hw (Or.inr rfl)
  rw [Exact,← b.lanes_closure c]
  exact (GNS.outer_exact he).trans ((GNS.completed_local hμ hR).isotone (b.lanes_inside c))

theorem lane_cutout (ho : IsOpen A) (hb : IsBounded A) (hi : b.E ⊆ A)
    (he : Exact (planeNet (completedGround hμ hR).net) A) :
    Exact (planeNet (completedGround hμ hR).net) (A \ closure (interior (b.trimmed c).hole)) := by
  have ha : b.active false := Or.inr rfl
  have hv := h.exact_cutout ho hb he (b.lane_open c false) (b.lane_cover c ha)
    ((b.lane_inside c ha).trans hi) (b.lane_inset hc false)
  rw [← b.lanes_closure c,lanes]
  split
  · next hn =>
      have hh : b.active true := Or.inl hn
      rw [closure_union,← sdiff_sdiff]
      exact h.exact_cutout (ho.sdiff isClosed_closure) (hb.subset sdiff_subset) hv
        (b.lane_open c true) (b.lane_cover c hh)
        (fun _ hz => ⟨hi (b.lane_inside c hh hz),disjoint_left.mp (b.lane_gap c).symm hz⟩)
        (b.lane_inset hc true)
  exact hv

theorem lane_unions (hw : Windows b.E b.U b.V)
    (he : ExactUnions (planeNet (completedGround hμ hR).net) b.E b.U b.V) :
    ExactUnions (planeNet (completedGround hμ hR).net)
      (b.E \ closure (interior (b.trimmed c).hole)) b.U b.V := by
  have hi : closure (interior (b.trimmed c).hole) ⊆ b.E :=
    (closure_mono (interior_subset.trans inter_subset_left)).trans b.hole_closure
  have ht {U A : Set ℂ} (hd : Disjoint U b.E) :
      (A \ closure (interior (b.trimmed c).hole)) ∪ U =
      (A ∪ U) \ closure (interior (b.trimmed c).hole) := by
    refine Subset.antisymm (union_subset (sdiff_subset_sdiff_left subset_union_left)
      (fun _ hz => ⟨Or.inr hz,fun hh => disjoint_left.mp hd hz (hi hh)⟩)) ?_
    exact fun _ hz => hz.1.imp_left fun ha => ⟨ha,hz.2⟩
  refine ⟨b.lane_cutout h hc hw.base hw.base_bound Subset.rfl he.base,?_,?_,?_⟩
  · rw [ht b.left]
    exact b.lane_cutout h hc (hw.base.union hw.left) (hw.base_bound.union hw.left_bound)
      subset_union_left he.left
  · rw [ht b.right]
    exact b.lane_cutout h hc (hw.base.union hw.right) (hw.base_bound.union hw.right_bound)
      subset_union_left he.right
  rw [ht b.left,ht b.right]
  exact b.lane_cutout h hc ((hw.base.union hw.left).union hw.right)
    ((hw.base_bound.union hw.left_bound).union hw.right_bound)
    (subset_union_left.trans subset_union_left) he.full

theorem opening_flex (f : (b.trimmed c).Bend x y)
    (hv : ((b.trimmed c).flex f).Valid) (hr : ((b.trimmed c).flex f).gate.Regions)
    (hw : Windows b.E b.U b.V)
    (he : ExactUnions (planeNet (completedGround hμ hR).net) b.E b.U b.V) :
    GateOpening (planeNet (completedGround hμ hR).net) ((b.trimmed c).flex f) := by
  obtain ⟨hg,hp⟩ := GNS.gate_exact (hμ := hμ) (hR := hR) hv.cuts.inner
    (hr.boundary b.seam) (fun k _ => b.inner_windows k) (fun k _ => b.central_regular h k)
  refine ⟨hg,hp,hv.open_wing,hv.inlet_direct hr hw.base hw.left,
    hv.outlet_direct hr hw.base hw.right,b.lane_exact h hc,?_,?_⟩
  · change ExactUnions _ ((interior b.E) \ closure (interior (b.trimmed c).hole))
      (interior b.U) (interior b.V)
    rw [hw.base.interior_eq,hw.left.interior_eq,hw.right.interior_eq]
    exact b.lane_unions h hc hw he
  change ExactUnions _ (interior b.E) (interior b.U) (interior b.V)
  rwa [hw.base.interior_eq,hw.left.interior_eq,hw.right.interior_eq]

end UniqueCFT.Entropy.Sweep.ArcLoop.Board
end
