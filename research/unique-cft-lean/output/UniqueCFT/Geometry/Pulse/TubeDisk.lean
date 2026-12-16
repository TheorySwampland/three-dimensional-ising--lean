module

public import UniqueCFT.Geometry.Pulse.TubeEdge
import Mathlib.Tactic.Linarith

/-! Points of a spacelike graph passing through the circle are split
by the two projected rim arcs. Inside the projected circle they lie
in the causal disk; on either rim they lie at time zero. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.TubeGraph

open Wedge Set Metric

variable {R L : ℝ} {b c : ℝ → ℝ} {right : Bool} {f : Slice}
    (h : TubeGraph f R L right b c) {p q : Point}

include h

theorem disk_of_projection (hq : q ∈ f.graph) (hu : |q.2.2| < R)
    (hx : |q.2.1| < width R q.2.2) : q ∈ disk R := by
  refine mem_disk_iff.mpr ⟨hu,hx,fun r u hv => f.separate hq (h.circle _ _ hv) ?_⟩
  intro he
  rw [he] at hx
  have hw : 0 ≤ width R u := Real.sqrt_nonneg _
  cases r <;> simp [rim, abs_of_nonneg hw] at hx

theorem disk_causal (hp : p ∈ disk R) (hq : q ∈ f.graph) (hn : ¬spacelike p q) :
    q ∈ disk R := by
  let M (v : ℝ × ℝ) := min (R - |v.2|) (width R v.2 - |v.1|)
  obtain ⟨hu,hx,he⟩ := mem_disk_iff.mp hp
  have hm : 0 < M q.2 := by
    refine Slice.projected_barrier hq hn (by unfold M; fun_prop)
      (lt_min (sub_pos.mpr hu) (sub_pos.mpr hx)) ?_
    rintro ⟨x,u⟩ hz
    have hl : |u| ≤ R := sub_nonneg.mp (le_min_iff.mp hz.ge).1
    have hr : |x| ≤ width R u := sub_nonneg.mp (le_min_iff.mp hz.ge).2
    have hw : |x| = width R u := by
      rcases hl.eq_or_lt with h | h
      · have h₀ : width R u = 0 := by rw [width, ← h, sq_abs, sub_self, Real.sqrt_zero]
        exact hr.antisymm (h₀.trans_le (abs_nonneg _))
      · exact hr.eq_or_lt.resolve_right fun h' =>
          (lt_min (sub_pos.mpr h) (sub_pos.mpr h')).ne hz.symm
    obtain ⟨r,hr'⟩ : ∃ r : Bool, orient r (width R u) = x := by
      rcases le_total 0 x with h | h
      · exact ⟨true,(abs_of_nonneg h).symm.trans hw |>.symm⟩
      · exact ⟨false, by rw [orient_false, ← hw, abs_of_nonpos h, neg_neg]⟩
    exact ⟨_,h.circle r u (abs_le.mp hl),Prod.ext hr' rfl,he r u (abs_le.mp hl)⟩
  exact h.disk_of_projection hq (sub_pos.mp (lt_min_iff.mp hm).1)
    (sub_pos.mp (lt_min_iff.mp hm).2)

theorem on_rim (hq : q ∈ f.graph) (hu : |q.2.2| < R)
    (hx : orient right q.2.1 = width R q.2.2) : q ∈ plane '' sphere 0 R := by
  let u := q.2.2
  have hv : orient right (width R u) = q.2.1 := by rw [← hx, orient_twice]
  have he : q = rim R right u := by
    by_contra hn
    have ht := f.separate hq (h.circle right u (abs_le.mp hu.le)) hn
    simp only [spacelike, rim, hv, show q.2.2 = u from rfl, sub_self, mul_zero, zero_pow
      (show 2 ≠ 0 by decide), add_zero, lt_self_iff_false] at ht
  refine ⟨⟨orient right (width R u),u⟩, ?_, he.symm⟩
  have hw : width R u ^ 2 + u ^ 2 = R ^ 2 := by
    have hg := pow_le_pow_left₀ (abs_nonneg q.2.2) hu.le 2
    rw [sq_abs] at hg
    rw [width,Real.sq_sqrt (sub_nonneg.mpr hg),sub_add_cancel]
  rw [mem_sphere, dist_zero_right, ← sq_eq_sq₀ (norm_nonneg _) ((abs_nonneg _).trans hu.le),
    Complex.sq_norm, Complex.normSq_apply]
  cases right <;> simp [sq] at hw ⊢ <;> linarith

end UniqueCFT.Geometry.Pulse.TubeGraph
end
