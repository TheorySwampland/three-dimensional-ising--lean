module

public import UniqueCFT.Model.Loop.AnnularWindow
public import UniqueCFT.Model.Loop.Splice.Inward.VerticalStation
public import UniqueCFT.Lattice.Loop.Splice.Inward.VerticalCollar

/-! The exact annular collar is common to all four corners. Filling
only the observation frontiers compares the gate with its reverse. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice.Inward.Track.Vertical

open Set Metric Curve Narrow Pulse GNS.Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {m : NormalizationTest} {μ : FieldLaw} {a t : ℕ → ℝ}
    {R : WightmanFamily 2} {α : ℝ} {hμ : IsSubsequentialScalingLimit ν m a μ}
    {hR : IsWightmanReconstruction μ R}
    {p : Track} {B U V : Set ℂ} {q : ℝ} (h : Vertical p B U V)

include h in
theorem interior_regions :
    Region (interior B) ∧ Region (interior U) ∧ Region (interior V) ∧
      Windows (interior B) (interior U) (interior V) := by
  have ht : Bornology.IsBounded (closure (U ∪ B ∪ V)) :=
    isBounded_iff_forall_norm_le.mpr ⟨8*p.ρ,h.bound⟩
  have hu := ht.subset (subset_closure (s := U ∪ B ∪ V))
  have hb : Region (interior B) :=
    ⟨isOpen_interior,hu.subset (interior_subset.trans
      (subset_union_right.trans subset_union_left)),h.base_curve.mono frontier_interior_subset⟩
  have hx : Region (interior U) :=
    ⟨isOpen_interior,hu.subset (interior_subset.trans
      (subset_union_left.trans subset_union_left)),h.left_curve.mono frontier_interior_subset⟩
  have hy : Region (interior V) :=
    ⟨isOpen_interior,hu.subset (interior_subset.trans subset_union_right),
      h.right_curve.mono frontier_interior_subset⟩
  exact ⟨hb,hx,hy,hb.windows hx hy (h.left.symm.mono interior_subset interior_subset)
    (h.right.symm.mono interior_subset interior_subset) (h.gap.mono interior_subset interior_subset)⟩

theorem gate_opening_of_region (hf : FixedArmLimit hμ hR α t)
    (hq : 0 < q) (hl : p.ρ/4096 ≤ q)
    (hv : (h.line q hq).Valid) (hr : (h.line q hq).gate.Regions)
    (hs : CurveCover (rim p q)) (hd : Region (room p q))
    (hc : CurveCover (frontier (core p (q/2))))
    (hwhole : closure (U ∪ B ∪ V) = closure (interior U ∪ interior B ∪ interior V))
    (he : ExactUnions (planeNet (completedGround hμ hR).net)
      (interior B) (interior U) (interior V)) :
    LineCut.GateOpening (planeNet (completedGround hμ hR).net) (h.line q hq) := by
  obtain ⟨hb,hu,hw,hwin⟩ := h.interior_regions
  let D := interior (closure (room p q))
  have hi : room p q ⊆ D := hd.isOpen.subset_interior_iff.mpr subset_closure
  have hj : D ⊆ closure (room p q) := interior_subset
  have heq : closure D = closure (room p q) :=
    Subset.antisymm (closure_minimal hj isClosed_closure) (closure_mono hi)
  have hD : Region D := ⟨isOpen_interior,hd.bounded.closure.subset hj,
    hd.curve.mono (frontier_interior_subset.trans frontier_closure_subset)⟩
  have hn : (room p q).Nonempty := ⟨p.midpoint,.inl (core_center p hq)⟩
  have hex := GNS.outer_exact (hf.outer_inset hd.isOpen hd.bounded hn (room_inset p hq))
  have hx : Exact (planeNet (completedGround hμ hR).net) D := by
    rw [Exact,heq]
    exact hex.trans ((GNS.completed_local hμ hR).isotone hi)
  have ha : Region (core p (q/2)) :=
    ⟨core_open _ _,hd.bounded.subset (subset_closure.trans (core_inside p hq)),hc⟩
  have ht : closure (U ∪ B ∪ V) = closure (interior B ∪ interior U ∪ interior V) := by
    rw [hwhole,union_comm (interior U)]
  apply h.station_opening hf hq hv hr hs
  refine ⟨hv.open_wing,?_,?_,?_,?_,?_⟩
  · have hh := hv.inlet_cover hr (A := (closure (U ∪ B ∪ V))ᶜ) isClosed_closure.isOpen_compl
      hu.isOpen Subset.rfl (h.left_curve.mono fun _ hz =>
        ⟨subset_closure hz.1,fun h => hz.2 (.inr h)⟩)
    rwa [interior_interior] at hh
  · have hh := hv.outlet_cover hr (A := (closure (U ∪ B ∪ V))ᶜ) isClosed_closure.isOpen_compl
      hw.isOpen Subset.rfl (h.right_curve.mono fun _ hz =>
        ⟨subset_closure hz.1,fun h => hz.2 (.inr h)⟩)
    rwa [interior_interior] at hh
  · change Exact _ (interior (room p q)ᶜ)
    rw [interior_compl]
    exact hex.outside
  · have hg : (h.line q hq).gate.inner.openedBase (interior (closure (U ∪ B ∪ V))ᶜ) =
        D \ closure (interior B ∪ interior U ∪ interior V) := by
      rw [Gate.openedBase,isClosed_closure.isOpen_compl.interior_eq,ht]
      change (closure _)ᶜ \ closure (interior (room p q)ᶜ) = _
      rw [interior_compl,closure_compl]
      ext z
      simp only [D,mem_sdiff,mem_compl_iff,not_not,and_comm]
    rw [hg]
    exact hf.annular_unions ha hD hb hu hw hwin ⟨_,core_center p (half_pos hq)⟩
      ((core_inside p hq).trans hi) (ht.symm.subset.trans (h.whole_core hl)) (core_inset p (half_pos hq))
      hx he
  rw [isClosed_closure.isOpen_compl.interior_eq,ht]
  exact GNS.exact_reverse hμ hR (hwin.general hb.curve hu.curve hw.curve) he

end UniqueCFT.Entropy.Sweep.Splice.Inward.Track.Vertical
end
