module

public import UniqueCFT.Entropy.Pulse.Normalization
public import UniqueCFT.Entropy.Pulse.Openings
public import UniqueCFT.Entropy.Pulse.Physical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# From inclusion bounds to costs of actual pulse words

Both inclusion charges are measured from a common smaller profile.
Bounding each of them by the same number gives the absolute value
bound on their difference without doubling the constant.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Pulse Geometry.Wedge PulseWord PulseWord.Algebra Filter
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {N : Net H} {R h τ k b : ℝ} {s : Speed R h τ k}
    {P : ∀ L : ℝ, Rails (2*R) L → Prop}

namespace Normalization

variable (d : Normalization Ω s P)

/-- The two positive charges in the coarse estimate may use any
common lower pair separately for each word. -/
def BoundedBy (C : ℝ) : Prop :=
  ∀ (w : PulseWord) (hw : Pure w),
    let p := Path.pulses w
    let L := duration h p
    let i := d.reference (duration_nonneg s.step.le p)
    let j := d.profile (Path.straight_pulses hw)
    ∃ z, z ≤ i ∧ z ≤ j ∧
      (d.family L).cost z i ≤ C * (1 + L) ∧ (d.family L).cost z j ≤ C * (1 + L)

theorem linearCap (v : Vacuum Ω) {C : ℝ} (hc : 0 ≤ C) (hb : d.BoundedBy C) :
    Path.LinearCap d.signed (C * (1 + h)) := by
  refine ⟨mul_nonneg hc (add_nonneg zero_le_one s.step.le),?_⟩
  intro w hw
  obtain ⟨z,hzi,hzj,hi,hj⟩ := hb w hw
  rw [signed, dite_eq_left (Path.straight_pulses hw), RailFamily.signed_eq _ v hzi hzj]
  have hu : C * (1 + duration h (Path.pulses w)) ≤ C * (1 + h) * (1 + w.length : ℝ) := by
    rw [duration, Path.endpoint_pulses, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hc
    dsimp
    linarith only [s.step.le, Nat.cast_nonneg (α := ℝ) w.length]
  refine le_trans (abs_le.mpr ⟨?_,?_⟩) hu
  · exact neg_le_sub_iff_le_add.mpr (le_add_of_nonneg_of_le ENNReal.toReal_nonneg hi)
  · exact sub_le_iff_le_add.mpr (le_add_of_le_of_nonneg hj ENNReal.toReal_nonneg)

variable [TopologicalSpace.SeparableSpace H]

/-- Realize the signed word costs on the local net. All pulse and
disk tests are supplied by local approximability and cyclicity. -/
def costs (a : LocalData N Ω) (v : Vacuum Ω) {u : Frames N Ω h τ k}
    (hg : Gluing N R h τ k) (x : u.Insertions R d.signed)
    (he : ∃ K : ℝ, 0 ≤ K ∧ ∀ p i,
      full N Ω R h τ k p [i] ≤ ENNReal.ofReal (K * (1 + p.length : ℝ)))
    {C : ℝ} (hc : 0 ≤ C) (hb : d.BoundedBy C)
    (hu : limsup (Path.capRate d.signed h) atTop ≤ b) : Costs N Ω R h τ k b where
  signed := d.signed
  openings := by
    obtain ⟨_,_,he⟩ := he
    intro p q hp
    exact Pulse.Insertions.openings x (a.cuts s hg u) v
      ((a.realizes v s hg u).finite_of_singleton (v.chain.cut_chain v.symmetric)
        (fun l i => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (he l i))) hp
  extend := he
  coarse := ⟨_,d.linearCap v hc hb⟩
  flat_zero := d.flat_zero
  guard := hu

end Normalization
end UniqueCFT.Entropy.Pulse
end
