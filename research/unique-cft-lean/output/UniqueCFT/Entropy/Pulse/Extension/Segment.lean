module

public import UniqueCFT.Entropy.Pulse.Stages
public import UniqueCFT.Entropy.Pulse.Platform

/-! Finiteness can be read on the relative commutant even before
identifying it with the actual segment. The forward implication uses
finite-cost removal. In the opposite direction inclusion suffices. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {A B L D E R : VonNeumannAlgebra H}

theorem external_le_of_segment (hΩ : ‖Ω‖ = 1) (hd : D ≤ A) (he : E ≤ A)
    (h : A ≤ B) (ha : Apart B (join L R)) (hb : Apart L R) :
    external Ω L D E R A ≤ external Ω L D E R B := by
  have hl := ha.mono le_rfl (le_join_left _ _)
  have hr := ha.mono le_rfl (le_join_right _ _)
  exact add_le_add
    (chargeAt_le_of_interval hΩ le_rfl h (hl.mono (hd.trans h) le_rfl) hl)
    (chargeAt_le_of_interval hΩ le_rfl (join_mono h le_rfl)
      (hr.mono (he.trans h) le_rfl) (hr.join_left hb))

variable [TopologicalSpace.SeparableSpace H] {ι : Type*} [Preorder ι] {f : RailFamily Ω ι}
    {s : Station Ω} {i : ι}

theorem Station.Rejoins.loss_iff (x : s.Rejoins f) (v : Vacuum Ω)
    (hr : (spatialGain Ω).Represents Ω) (ha : Apart A s.both)
    (hd : s.start ≤ A) (he : s.finish ≤ A) (hc : cap A s.both = f.outer i) :
    (x.placement v).loss i ≠ ⊤ ↔ external Ω s.left s.start s.finish s.right A ≠ ⊤ := by
  constructor
  · intro hf
    have hz : A ≤ (x.placement v).segment i := by
      rw [(x.placement v).piece, ← hc]
      exact le_cap_cap ha
    exact ne_top_of_le_ne_top hf
      (external_le_of_segment v.unit hd he hz ((x.placement v).segment_apart i) s.arms)
  intro hf
  rw [Placement.loss,x.segment_eq v hr ha hd he hf hc]
  exact hf

end UniqueCFT.Entropy.PulseWord.Algebra

namespace UniqueCFT.Entropy.Pulse.DiskSeam

open Geometry.Wedge Geometry.Pulse PulseWord PulseWord.Algebra
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {N : Net H} {Ω : H} {R h τ k : ℝ}
    {u : Frames N Ω h τ k} (c : DiskSeam u R) (V : RailMotion N Ω R)
    {ι : Type*} [Preorder ι] {f : RailFamily Ω ι}

include c V in
theorem placement_finite (v : Vacuum Ω) (hr : (spatialGain Ω).Represents Ω)
    (hg : Gluing N R h τ k) {a : Station Ω} (x : a.Rejoins f)
    {l p r : Path} {i : ι} (he : a = c.station V l p r)
    (ho : (wholeTube N R h τ k (l++p++r)).commutant = f.outer i) :
    (x.placement v).loss i ≠ ⊤ ↔
      full N Ω R h τ k l p ≠ ⊤ ∧ full N Ω R h τ k (l++p) r ≠ ⊤ := by
  subst a
  rw [x.loss_iff v hr (c.apart V l p r) (le_join_left _ _) (V.finish_le u hg l p)
    ((V.segment_cap u hg l p r).trans ho),c.external_eq V v l p r,ENNReal.add_ne_top]

end UniqueCFT.Entropy.Pulse.DiskSeam
end
