module

public import UniqueCFT.Geometry.ArcRetention
public import UniqueCFT.Geometry.ArcSide

/-! Each positive repair arc supports a full disk inside the actual
patch and each negative arc supports a full disk in its exterior. The
small angle threshold is independent of both radii. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry

open Metric Set

/-- The full tangent disk lies on the side prescribed by the signed
curvature radius. The disk center is constant along the whole arc. -/
def Supports (A : Set ℂ) (p u : Plane) (s : ℝ) : Prop :=
  ball (asComplex (p - s • u)) |s| ⊆ if 0 < s then A else Aᶜ

theorem Supports.reanchor {A : Set ℂ} {p u : Plane} {s : ℝ}
    (h : Supports A p u s) (v : Plane) : Supports A (arcEnd p u v s) v s := by
  have he : arcEnd p u v s - s • v = p - s • u := by
    rw [arcEnd, smul_sub]
    abel
  rwa [Supports, he]

namespace FourArc

variable {g : CapGraph} {R r a : ℝ}

theorem Patch.contact (h : Patch g R r a) {p : Plane} (hp : p ∈ chain R r a) :
    p.1 ∈ Icc 0 g.b ∧ g.height p.1 = p.2 :=
  ⟨by rw [h.endx]; exact (h.tiny.graph h.outer h.inner).1.bounds hp, h.trace _ hp⟩

theorem Patch.support₀ (h : Patch g R r a) (ho : Ordered a) :
    Supports g.body (p₀ R r a) (n₀ a) r := by
  obtain ⟨hx,hy⟩ := h.contact (Or.inl (Or.inl (Or.inl h.first.graph.start)))
  rw [Supports, abs_of_pos h.inner, ite_eq_left h.inner]
  apply CapGraph.positive_disk h.inner h.tiny.up₀ rfl hx hy
  intro w hw
  exact away h.inner.le (h.safe_wall ho hw).first

theorem Patch.support₁ (h : Patch g R r a) (ho : Ordered a) :
    Supports g.body (p₁ R r a) (n₁ a) (-R) := by
  obtain ⟨hx,hy⟩ := h.contact (Or.inl (Or.inl (Or.inr h.second.graph.start)))
  rw [Supports, abs_neg, abs_of_pos h.outer, ite_eq_right (neg_lt_zero.mpr h.outer).not_gt]
  apply CapGraph.negative_disk h.outer h.tiny.up₁ rfl hx hy
  intro w hw
  exact away h.outer.le (h.safe_wall ho hw).second

theorem Patch.support₂ (h : Patch g R r a) (ho : Ordered a) :
    Supports g.body (p₂ R r a) (n₂ a) r := by
  obtain ⟨hx,hy⟩ := h.contact (Or.inl (Or.inr h.third.graph.start))
  rw [Supports, abs_of_pos h.inner, ite_eq_left h.inner]
  apply CapGraph.positive_disk h.inner h.tiny.up₂ rfl hx hy
  intro w hw
  exact away h.inner.le (h.safe_wall ho hw).third

theorem Patch.support₃ (h : Patch g R r a) (ho : Ordered a) :
    Supports g.body (p₃ R r a) (n₃ a) (-R) := by
  obtain ⟨hx,hy⟩ := h.contact (Or.inr h.fourth.graph.start)
  rw [Supports, abs_neg, abs_of_pos h.outer, ite_eq_right (neg_lt_zero.mpr h.outer).not_gt]
  apply CapGraph.negative_disk h.outer h.tiny.up₃ rfl hx hy
  intro w hw
  exact away h.outer.le (h.safe_wall ho hw).fourth

end FourArc
end UniqueCFT.Geometry
end
