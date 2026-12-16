module

public import UniqueCFT.Selection.Loop.Cost

/-! Replace the five contact conditions by one absolute charge per
repair, and the original upper contact by one further charge. The
bounds can be supplied on any common full-measure subset. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open MeasureTheory Filter UniqueCFT.Geometry Entropy Entropy.Sweep
open scoped Topology

variable {Ω ι : Type*} [MeasurableSpace Ω]

/-- An integrable majorant with vanishing test integral. -/
def VanishingMajorant (l : Filter ι) (μ : ι → Measure Ω) (c : ι → Ω → ℝ) : Prop :=
  ∃ f, TestedNull l μ f ∧ ∀ᶠ i in l, ∀ᵐ z ∂μ i, c i z ≤ f i z

theorem VanishingMajorant.test {l : Filter ι} {μ : ι → Measure Ω} {c f : ι → Ω → ℝ}
    (h : VanishingMajorant l μ c) (hi : ∀ i, Integrable (f i) (μ i))
    (hb : ∀ᶠ i in l, ∀ z, |f i z| ≤ c i z) : TestedNull l μ f := by
  obtain ⟨d,hd,he⟩ := h
  exact hd.of_bound (Eventually.of_forall hi)
    ((he.and hb).mono fun _ hv => hv.1.mono fun z hz => (hv.2 z).trans hz)

namespace AngularProbe

variable {P : AngularProfile} {S : Finset Site → ℝ} {M : ℝ}
    {Q : AngularProbe P Ω} {h : LoopData P S M} {t : ℕ → ℝ} {a : RepairAperture P}

private theorem wing_limit {w : ℕ × ℕ → Sample Ω → WingReading} {m : ℕ × ℕ → WingReading}
    (hw : ∀ ij, WingTest (Q.law t ij) (w ij) (m ij))
    (hc : VanishingMajorant iteratedTail (Q.law t) (Q.repairPrice h a t))
    (he : ∀ᶠ ij in iteratedTail, ∀ z, Repair.JointBound (w ij z)
      (Q.loop h t ij z).read (Q.baseline h t ij z) (a.atPair ij) (Q.repairPrice h a t ij z)) :
    WingComparison iteratedTail (Q.law t) a.atPair (fun ij z => (Q.loop h t ij z).read)
      (Q.baseline h t) w := by
  constructor
  · exact hc.test (fun ij => (hw ij).pos.integrable.sub (Q.baseline_finite h t ij).1)
      (he.mono fun _ hj z => (hj z).pos)
  · exact hc.test (fun ij => (hw ij).neg.integrable.sub (Q.baseline_finite h t ij).2.1)
      (he.mono fun _ hj z => (hj z).neg)
  apply TestedNull.small
  apply hc.test _ (he.mono fun _ hj z => (hj z).normal)
  intro ij
  obtain ⟨_,hq⟩ := Q.loop_finite h t ij
  exact ((hw ij).pressure.integrable.sub hq.pressure.integrable).const_mul _

theorem repair_limit (hd : ExteriorDecay S)
    (hc : VanishingMajorant iteratedTail (Q.law t) (Q.repairPrice h a t)) :
    Q.RepairLimit h a t := by
  have he := Q.repair_estimate h hd a t
  obtain ⟨m,hm⟩ := Q.series_test h.entropy a t
  constructor
  · have hi := hc.test (f := fun ij z => a.atPair ij * (Q.series h.entropy a t ij z).cost)
      (fun ij => (Q.repair_finite h.entropy t ij (a.tiny ij.1)).2.const_mul _)
      (he.mono fun _ hj z => (hj z).middle)
    simpa only [TestedError, integral_const_mul] using hi.small
  · apply TestedNull.small
    apply hc.test _ (he.mono fun _ hj z => (hj z).start)
    intro ij
    obtain ⟨_,hq⟩ := Q.loop_finite h t ij
    exact (hm ij).lower.integrable.sub hq.lower.integrable
  · exact wing_limit (m := fun ij => (m ij).first) (fun ij => (hm ij).first) hc
      (he.mono fun _ hj z => (hj z).first)
  · exact wing_limit (m := fun ij => (m ij).second) (fun ij => (hm ij).second) hc
      (he.mono fun _ hj z => (hj z).second)
  · exact wing_limit (m := fun ij => (m ij).third) (fun ij => (hm ij).third) hc
      (he.mono fun _ hj z => (hj z).third)
  exact hc.test (fun ij => (hm ij).exit.integrable.sub (Q.baseline_finite h t ij).2.2)
    (he.mono fun _ hj z => (hj z).exit)

theorem contact_limit (hd : ExteriorDecay S)
    (hp : SineControl iteratedTail (Q.law t) (fun ij z => (Q.baseline h t ij z).pos))
    (hn : SineControl iteratedTail (Q.law t) (fun ij z => (Q.baseline h t ij z).neg))
    (hx : SineControl iteratedTail (Q.law t) (fun ij z => (Q.baseline h t ij z).exit))
    (hc : VanishingMajorant iteratedTail (Q.law t) (Q.upperPrice S t)) :
    Q.ContactLimit h t := by
  refine ⟨hp,hn,hx,hc.test ?_ (Eventually.of_forall (Q.upper_estimate h hd t))⟩
  intro ij
  obtain ⟨_,hq⟩ := Q.loop_finite h t ij
  apply ((hq.upper.integrable.sub hq.bulk.integrable).sub (Q.baseline_finite h t ij).1).congr
  exact Eventually.of_forall fun z => (Q.loop h t ij z).upper_difference
    (Q.baseline h t ij z).pos (Q.upper_match h t ij z).1 (Q.upper_match h t ij z).2

end AngularProbe
end UniqueCFT.Selection
end
