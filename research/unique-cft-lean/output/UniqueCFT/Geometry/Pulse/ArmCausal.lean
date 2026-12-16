module

public import UniqueCFT.Geometry.Pulse.ProjectedBarrier
public import UniqueCFT.Geometry.Pulse.Open
import Mathlib.Tactic.Linarith

/-! If the sweeping semicircles lie in a strict graph, that graph
contains a complete Cauchy section of the open arm. Crossing any of
the four sides is excluded by the projected causal barrier. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse

open Wedge Set

variable {f : Slice} {R L : ℝ} {right : Bool} {b c : ℝ → ℝ}

private def margin (R L : ℝ) (right : Bool) (b : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  min (R - |p.2|) (min (orient right p.1 - width R p.2)
    (width R p.2 + L + b L * p.2 - orient right p.1))

private theorem margin_pos {v : ℝ × ℝ} :
    0 < margin R L right b v ↔ |v.2| < R ∧ width R v.2 < orient right v.1 ∧
      orient right v.1 < width R v.2 + L + b L * v.2 := by
  simp only [margin, lt_min_iff, sub_pos]

private theorem oriented_eq {x y : ℝ} (h : orient right x = y) : orient right y = x := by
  rw [← h, orient_twice]

private theorem margin_edge (hL : 0 < L) (hR : 0 < R) (hb : Continuous b) (hb₀ : b 0 = 0)
    (v : ℝ × ℝ) (hv : margin R L right b v = 0) :
    (∃ u ∈ Icc (-R) R, (rim R right u).2 = v) ∨
    ∃ z ∈ boundary R, (cap R right (z.2 * L) (b (z.2 * L)) (c (z.2 * L)) z.1).2 = v := by
  rcases v with ⟨x,u⟩
  have hn := hv.ge
  simp only [margin, le_min_iff, sub_nonneg] at hn
  have hu : u ∈ Icc (-R) R := abs_le.mp hn.1
  rcases hn.2.1.eq_or_lt with hi | hi
  · exact Or.inl ⟨u, hu, Prod.ext (oriented_eq hi.symm) rfl⟩
  right
  rcases hn.2.2.eq_or_lt with he | he
  · refine ⟨(u,1), Or.inl ⟨hu,rfl⟩, ?_⟩
    simp only [one_mul, cap, oriented_eq he]
  have hs : |u| = R := hn.1.eq_or_lt.resolve_right fun h =>
    (margin_pos.mpr ⟨h,hi,he⟩).ne' hv
  have hside : u ∈ ({-R, R} : Set ℝ) := by
    rcases (abs_eq hR.le).mp hs with h | h
    · exact Or.inr h
    · exact Or.inl h
  let G (a : ℝ) := width R u + a + b a * u
  have hc : Continuous G := by unfold G; fun_prop
  obtain ⟨a, ha, hea⟩ := intermediate_value_Icc hL.le hc.continuousOn
    (show orient right x ∈ Icc (G 0) (G L) from ⟨by simpa [G,hb₀] using hi.le, he.le⟩)
  refine ⟨(u,a/L), Or.inr ⟨hside, div_nonneg ha.1 hL.le, (div_le_one hL).mpr ha.2⟩, ?_⟩
  simp only [cap, div_mul_cancel₀ a hL.ne']
  exact Prod.ext (oriented_eq hea.symm) rfl

theorem arm_causal
    (hgraph : ∀ a ∈ Icc 0 L, ∀ u ∈ Icc (-R) R, cap R right a (b a) (c a) u ∈ f.graph)
    (hL : 0 < L) (hR : 0 < R) (hc : Continuous c) (hb : Continuous b)
    (hc₀ : c 0 = 0) (hb₀ : b 0 = 0) :
    ∀ x ∈ arm R L right b c, ∀ y ∈ f.graph, ¬spacelike x y → y ∈ arm R L right b c := by
  have hr : ∀ u ∈ Icc (-R) R, rim R right u ∈ f.graph := fun u hu => by
    simpa [cap, rim, hb₀, hc₀] using hgraph 0 (left_mem_Icc.mpr hL.le) u hu
  have he : ∀ z ∈ boundary R,
      cap R right (z.2 * L) (b (z.2 * L)) (c (z.2 * L)) z.1 ∈ f.graph := by
    intro z hz
    have hs := boundary_fraction hz
    apply hgraph _ ⟨mul_nonneg hs.1 hL.le, mul_le_of_le_one_left hL.le hs.2⟩
    rcases hz with hz | hz
    · exact hz.1
    rcases hz.1 with h | h
    · exact (show z.1 = -R from h).symm ▸ left_mem_Icc.mpr (neg_le_self hR.le)
    · exact (show z.1 = R from h).symm ▸ right_mem_Icc.mpr (neg_le_self hR.le)
  rw [arm_eq_rawArm _ _ _ hb hc]
  intro x hx y hy hn
  have hsep : ∀ z ∈ f.graph, spacelike x z → spacelike y z :=
    fun z hz hxz => f.separate hy hz (fun he => hn (he.symm ▸ hxz))
  have hpos : 0 < margin R L right b y.2 := by
    apply Slice.projected_barrier hy hn (by unfold margin; fun_prop)
      (margin_pos.mpr ⟨hx.1.1,hx.1.2.1,hx.2.1⟩)
    intro v hv
    rcases margin_edge (c := c) hL hR hb hb₀ v hv with ⟨u,hu,huv⟩ | ⟨z,hz,hzv⟩
    · exact ⟨_,hr u hu,huv,hx.1.2.2 u hu⟩
    · exact ⟨_,he z hz,hzv,hx.2.2 z hz⟩
  obtain ⟨h₁,h₂,h₃⟩ := margin_pos.mp hpos
  exact ⟨⟨h₁,h₂,fun u hu => hsep _ (hr u hu) (hx.1.2.2 u hu)⟩,
    h₃,fun z hz => hsep _ (he z hz) (hx.2.2 z hz)⟩

end UniqueCFT.Geometry.Pulse
end
