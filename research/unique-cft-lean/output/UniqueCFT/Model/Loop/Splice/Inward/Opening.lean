module

public import UniqueCFT.Model.Loop.Splice.Inward.Channel
public import UniqueCFT.Model.Loop.GuardFlex
public import UniqueCFT.Lattice.Loop.Splice.Inward.Tight
import Mathlib.Tactic.Linarith

/-! The same displaced channel opens all four primary observations.
The local contacts may be trimmed afterwards because the opening
uses their common base and the original two whole wings. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice.Inward.Track

open Anchor Set Metric Narrow Curve Pulse GNS.Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p₀ : NormalizationTest} {μ : FieldLaw}
    {ξ : ℕ → ℝ} {R : WightmanFamily 2}
    (p : Track) (hμ : IsSubsequentialScalingLimit ν p₀ ξ μ) (hR : IsWightmanReconstruction μ R)
    {a : ℝ}

theorem slot_cover : CurveCover (frontier p.hole) := p.slot_eq ▸ p.slot_curve p.ρ

theorem wing_edge (hv : p.plan.Valid) (i : Bool) :
    CurveCover (p.plan.gate.inner.wing i \
      (p.plan.gate.inner.openedBase p.center ∪ p.addition i)) := by
  apply p.slot_cover.mono
  rintro z ⟨hz,hn⟩
  have hm : z ∈ p.plan.wing i := interior_subset hz
  have hb : z ∈ p.center \ p.hole := by
    rcases hm.1 with (hu|hu)|ha
    · cases i
      · exact (hn (Or.inr hu)).elim
      exact ((hv.inlet _ hu).not_ge (neg_pos.mp hm.2.2).le).elim
    · cases i
      · exact ((hv.outlet _ hu).not_ge hm.2.2.le).elim
      exact (hn (Or.inr hu)).elim
    exact ha
  have ht : z ∈ closure (interior p.hole) := by_contra fun h => hn (Or.inl ⟨hb.1,h⟩)
  exact ⟨closure_mono interior_subset ht,fun h => hb.2 (interior_subset h)⟩

theorem slot_unions (ha : 0 < a) (hρ : p.ρ ∈ Ioo a (2*a))
    (hp : p.Prepared (planeNet (completedGround hμ hR).net) a p.ρ)
    (he : ExactUnions (planeNet (completedGround hμ hR).net) p.center
      (p.addition false) (p.addition true)) :
    ExactUnions (planeNet (completedGround hμ hR).net)
      (p.plan.gate.inner.openedBase p.center) (p.addition false) (p.addition true) := by
  have hw : Windows p.center (p.addition false) (p.addition true) := placed p.rad _ _ _ _
  have hinc : p.shell a p.ρ ⊆ p.center :=
    (ball_subset_ball (by unfold GNS.channelRadius; linarith only [ha,hρ.2] :
      GNS.channelRadius p.r a p.ρ ≤ p.r)).trans subset_union_left
  have hcl : closure (interior p.hole) ⊆ p.shell a p.ρ :=
    (closure_minimal (interior_subset.trans sdiff_subset) isClosed_closedBall).trans
      (closedBall_subset_ball (by unfold GNS.channelRadius; linarith only [ha,hρ.1]))
  have hs := hp.2.2
  rw [channel,p.slot_eq] at hs
  have hf {D : Set ℂ} (hD : IsOpen D) (hb : Bornology.IsBounded D) (hi : p.center ⊆ D)
      (hd : Exact (planeNet (completedGround hμ hR).net) D) :
      Exact (planeNet (completedGround hμ hR).net) (D \ closure (interior p.hole)) :=
    GNS.exact_puncture hμ hR isOpen_ball hD isOpen_interior hb (hinc.trans hi)
      hcl (p.slot_cover.mono frontier_interior_subset) hp.2.1 hd hs
  have heq {D E : Set ℂ} (hd : Disjoint p.center E) :
      D \ closure (interior p.hole) ∪ E = (D ∪ E) \ closure (interior p.hole) := by
    have hh := hd.mono_left (hcl.trans hinc)
    refine Subset.antisymm (union_subset (sdiff_subset_sdiff_left subset_union_left)
      (fun _ hz => ⟨Or.inr hz,fun hx => disjoint_left.mp hh hx hz⟩)) ?_
    rintro z ⟨hz,hn⟩
    exact hz.elim (fun h => Or.inl ⟨h,hn⟩) Or.inr
  change ExactUnions _ (p.center \ closure (interior p.hole)) _ _
  refine ⟨hf hw.base hw.base_bound Subset.rfl he.base,?_,?_,?_⟩
  · rw [heq hw.base_left]
    exact hf (hw.base.union hw.left) (hw.base_bound.union hw.left_bound) subset_union_left he.left
  · rw [heq hw.base_right]
    exact hf (hw.base.union hw.right) (hw.base_bound.union hw.right_bound) subset_union_left he.right
  rw [heq hw.base_left,heq hw.base_right]
  exact hf ((hw.base.union hw.left).union hw.right)
    ((hw.base_bound.union hw.left_bound).union hw.right_bound)
    (subset_union_left.trans subset_union_left) he.full

theorem opening_dual (hv : p.plan.Valid) (ha : 0 < a) (hρ : p.ρ ∈ Ioo a (2*a))
    (hp : p.Prepared (planeNet (completedGround hμ hR).net) a p.ρ)
    (he : ExactUnions (planeNet (completedGround hμ hR).net) p.center
      (p.addition false) (p.addition true)) :
    p.plan.gate.inner.OpeningDual (planeNet (completedGround hμ hR).net)
      (interior p.plan.B) (interior p.plan.U) (interior p.plan.V) := by
  have hw : Windows p.plan.B p.plan.U p.plan.V := placed p.rad _ _ _ _
  rw [hw.base.interior_eq,hw.left.interior_eq,hw.right.interior_eq]
  have hh := hp.1
  rw [p.slot_eq] at hh
  refine ⟨?_,p.wing_edge hv false,p.wing_edge hv true,hh,p.slot_unions hμ hR ha hρ hp he,he⟩
  intro i
  refine isBounded_iff_forall_norm_le.mpr ⟨p.plan.R,?_⟩
  intro z hz
  have hm : z ∈ p.plan.wing i := interior_subset hz
  exact hv.support_le hm.1

theorem tight_opening_dual (hv : p.plan.Valid) (ha : 0 < a) (hρ : p.ρ ∈ Ioo a (2*a))
    (hp : p.Prepared (planeNet (completedGround hμ hR).net) a p.ρ)
    (he : ExactUnions (planeNet (completedGround hμ hR).net) p.center
      (p.addition false) (p.addition true)) :
    p.tightPlan.gate.inner.OpeningDual (planeNet (completedGround hμ hR).net)
      (interior p.tightPlan.B) (interior p.tightPlan.U) (interior p.tightPlan.V) := by
  have ho := p.opening_dual hμ hR hv ha hρ hp he
  exact ⟨ho.wing,ho.left,ho.right,ho.hole,ho.opened,ho.full⟩

end UniqueCFT.Entropy.Sweep.Splice.Inward.Track
end
