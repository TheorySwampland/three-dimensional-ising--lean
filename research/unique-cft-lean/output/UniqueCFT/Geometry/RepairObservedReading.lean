module

public import UniqueCFT.Geometry.RepairObservedField

/-! Common finite-law averages of the reduced four-arc readings.
No uniform bound on the normal pressure across scales is used. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry

open Real MeasureTheory FourArc

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

structure JointObservation (μ : Measure Ω) (w : Ω → JointReading) : Prop where
  before : Observed μ (fun x => (w x).before)
  after : Observed μ (fun x => (w x).after)
  normal : Observed μ (fun x => (w x).normal)

namespace FieldObservation

variable {F : Ω → RepairField} {s d R r β : Ω → ℝ}
    {p : Ω → Plane} (h : FieldObservation μ F)

include h

theorem joint (hp : Measurable p) (hs : Observed μ s) (hd : Observed μ d)
    (hb : Observed μ β) (u : Plane) :
    JointObservation μ (fun x =>
      ((F x).joint (p x) u (s x) (d x) (β x)).read (s x) (d x)) :=
  ⟨h.sine hp hs hb (angle u) (-1), h.sine hp hd hb (angle u) 1,
    ((hs.sign.mul (h.cosine hp hs hb (angle u) (-1))).add
      (hd.sign.mul (h.cosine hp hd hb (angle u) 1))).neg⟩

theorem test [IsFiniteMeasure μ] (hR : Observed μ R) (hr : Observed μ r) (hb : Observed μ β)
    (h₁ : ∀ x, 0 < R x) (h₂ : ∀ x, 0 < r x) (a : ℝ) :
    ∃ m, RepairTest μ (fun x => ((F x).sample (h₁ x) (h₂ x) a (β x)).reduced) m := by
  have hX := hR.measurable
  have hY := hr.measurable
  have hp : Measurable (fun x => p₀ (R x) (r x) a) := by unfold p₀; fun_prop
  have hq : Measurable (fun x => p₁ (R x) (r x) a) := by unfold p₁ arcEnd; fun_prop
  have hu : Measurable (fun x => p₂ (R x) (r x) a) := by unfold p₂ arcEnd; fun_prop
  have hv : Measurable (fun x => p₃ (R x) (r x) a) := by unfold p₃ arcEnd; fun_prop
  have hw : Measurable (fun x => p₄ (R x) (r x) a) := by unfold p₄ arcEnd; fun_prop
  have ht := hR.add ((Observed.const μ 2).mul hr)
  have hd := hR.add hr
  have h₀ := h.joint hp ht hr hb (n₀ a)
  have hf := h.joint hq hr hR.neg hb (n₁ a)
  have hg := h.joint hu hR.neg hr hb (n₂ a)
  have hh := h.joint hv hr hR.neg hb (n₃ a)
  have hi := h.joint hw hR.neg ht hb (n₄ a)
  have hy := h.bulk hr
  have hz := h.bulk hR
  exact ⟨⟨_, ⟨_, _, _⟩, ⟨_, _, _⟩, ⟨_, _, _⟩, _⟩,
    (hd.mul h₀.after).tested,
    ⟨(hd.mul (hf.before.sub hy)).tested, (hd.mul (hf.after.sub hz)).tested,
      (hd.mul hf.normal).tested⟩,
    ⟨(hd.mul (hg.after.sub hy)).tested, (hd.mul (hg.before.sub hz)).tested,
      (hd.mul hg.normal).tested⟩,
    ⟨(hd.mul (hh.before.sub hy)).tested, (hd.mul (hh.after.sub hz)).tested,
      (hd.mul hh.normal).tested⟩,
    (((Observed.const μ 2).mul hd).mul (hi.before.sub hz)).tested⟩

end FieldObservation
end UniqueCFT.Geometry
end
