module

public import UniqueCFT.Geometry.Pulse.TubeDisk
import Mathlib.Tactic.Linarith

/-! The planar disk and one arm together form a Cauchy section of the
swept tube outside the rim circle. All arguments include a stationary
tube of length zero. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse

open Wedge Set Metric

variable {R L : ℝ} {b c : ℝ → ℝ} {right : Bool} {f : Slice}
    {p q : Point}

theorem tubeMargin_disk (hL : 0 ≤ L) (had : Advances R L b)
    (hp : p ∈ disk R) (right : Bool) : 0 < tubeMargin R L right b p.2 := by
  obtain ⟨hu,hx,_⟩ := mem_disk_iff.mp hp
  have h := had L (right_mem_Icc.mpr hL) p.2.2 (abs_le.mp hu.le)
  refine tubeMargin_pos.mpr ⟨hu, ?_, ?_⟩
  · cases right <;> simp only [orient_true, orient_false] <;> linarith [(abs_lt.mp hx).1,(abs_lt.mp hx).2]
  · cases right <;> simp only [orient_true, orient_false] <;> linarith [(abs_lt.mp hx).1,(abs_lt.mp hx).2]

theorem tubeMargin_arm (hp : p ∈ arm R L right b c) :
    0 < tubeMargin R L right b p.2 := by
  have hx : p ∈ rawArm R L right b c := interior_subset hp
  have hw : 0 ≤ width R p.2.2 := Real.sqrt_nonneg _
  exact tubeMargin_pos.mpr ⟨hx.1.1, (neg_le_self hw).trans_lt hx.1.2.1,hx.2.1⟩

theorem boundary_cap_edge (hL : 0 ≤ L) (right : Bool) (b c : ℝ → ℝ)
    {z : ℝ × ℝ} (hz : z ∈ boundary R) :
    cap R right (z.2 * L) (b (z.2 * L)) (c (z.2 * L)) z.1 ∈ tubeEdge R L right b c := by
  have ha : z.2 * L ∈ Icc 0 L := ⟨mul_nonneg (boundary_fraction hz).1 hL,
    mul_le_of_le_one_left hL (boundary_fraction hz).2⟩
  rcases hz with h | h
  · rw [show z.2 = 1 from h.2, one_mul]
    exact Or.inl (Or.inr (mem_image_of_mem _ h.1))
  exact Or.inr ⟨(z.1,z.2 * L), ⟨h.1, ha⟩, rfl⟩

namespace TubeGraph

variable (h : TubeGraph f R L right b c) (hR : 0 < R) (hL : 0 ≤ L)

include h hR hL

theorem disk_subset (had : Advances R L b) :
    disk R ⊆ sweptTube R L right b c := by
  intro p hp
  refine ⟨tubeMargin_disk hL had hp right, ?_⟩
  intro q hq
  by_contra hn
  exact tubeEdge_excluded hR.le hq
    (tubeMargin_disk hL had (h.disk_causal hp (h.edge hR.le hL hq) hn) right)

theorem arm_subset (hc : Continuous c) (hb : Continuous b) (hc₀ : c 0 = 0) (hb₀ : b 0 = 0) :
    arm R L right b c ⊆ sweptTube R L right b c := by
  intro p hp
  refine ⟨tubeMargin_arm hp, ?_⟩
  rcases hL.eq_or_lt with he | hl
  · subst L
    have hu : p ∈ rawArm R 0 right b c := interior_subset hp
    exact (lt_irrefl _ (hu.1.2.1.trans (by simpa [hb₀] using hu.2.1))).elim
  intro q hq
  by_contra hn
  exact tubeEdge_excluded hR.le hq (tubeMargin_arm
    (arm_causal h.sweep hl hR hc hb hc₀ hb₀ p hp q (h.edge hR.le hL hq) hn))

theorem causal (hb : Continuous b) (hb₀ : b 0 = 0)
    (hp : p ∈ sweptTube R L right b c) (hq : q ∈ f.graph) (hn : ¬spacelike p q) :
    0 < tubeMargin R L right b q.2 := by
  refine Slice.projected_barrier hq hn (continuous_tubeMargin _ _ _ _) hp.1 ?_
  intro v hv
  obtain ⟨z,hz,he⟩ := tubeMargin_edge (c := c) hL hR.le hb hb₀ v hv
  exact ⟨z,h.edge hR.le hL hz,he,hp.2 z hz⟩

theorem split (hb : Continuous b) (hc : Continuous c) (hq : q ∈ f.graph)
    (hm : 0 < tubeMargin R L right b q.2)
    (hne : q ∉ plane '' sphere 0 R) : q ∈ disk R ∪ arm R L right b c := by
  obtain ⟨hu,hx,hy⟩ := tubeMargin_pos.mp hm
  rcases lt_trichotomy (orient right q.2.1) (width R q.2.2) with hi | he | ho
  · apply Or.inl
    apply h.disk_of_projection hq hu
    cases right
    · rw [orient_false] at hi hx
      exact abs_lt.mpr ⟨by linarith,by linarith⟩
    · exact abs_lt.mpr ⟨hx, hi⟩
  · exact (hne (h.on_rim hq hu he)).elim
  right
  rw [arm_eq_rawArm _ _ _ hb hc]
  refine ⟨⟨hu,ho,?_⟩,hy,?_⟩
  · intro u hv
    apply f.separate hq (h.circle _ _ hv)
    intro he
    rw [he] at ho
    simp [rim] at ho
  · intro z hz
    have he := boundary_cap_edge hL right b c hz
    exact f.separate hq (h.edge hR.le hL he) (fun hq' =>
      tubeEdge_excluded hR.le he (hq' ▸ hm))

end TubeGraph
end UniqueCFT.Geometry.Pulse
end
