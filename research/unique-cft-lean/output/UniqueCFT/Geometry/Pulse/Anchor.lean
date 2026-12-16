module

public import UniqueCFT.Geometry.Pulse.AnchorRemote
public import UniqueCFT.Geometry.Pulse.TailContact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The fixed rectangle and the two openings can be placed on the
same strict graph. The baseline is part of both planes. Away from the
baseline, the roof supports and the upper edge leave a uniform gap. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.Anchor

open Wedge Set

variable {u v D δ t : ℝ} {f g : Profile} {z y : ℂ} (h : Anchor u v D δ f g)

include h

theorem inner_margin (ht : 0 < t) (ht' : t < 1) (hz : 0 < z.im)
    (hy : z.im ≤ t*f z.re) (hw : y ∈ frontier (rectangle u v D)) (hn : y.im ≠ 0) :
    δ^2/2 ≤ Slice.square (tilt ht 0 (plane z)) (plane y) := by
  obtain ⟨hl,hr⟩ := h.inner _ (pos_of_mul_pos_right (hz.trans_le hy) ht.le)
  obtain ⟨h₀,h₁,h₂⟩ := coordinates ht ht' hz.le
    (hy.trans (mul_le_mul_of_nonneg_left (h.low _) ht.le))
  rw [frontier,(open_rectangle _ _ _).interior_eq,closure_rectangle h.length_pos h.depth_pos] at hw
  have hv : 0 < y.im := hw.1.2.1.lt_of_ne hn.symm
  simp only [Slice.square,tilt_apply,plane,add_zero]
  rcases lt_or_ge y.im D with hu|hu
  · have hd : δ ≤ |z.re-y.re| := by
      by_contra! he
      exact hw.2 ⟨⟨by linarith only [hl,(abs_lt.mp he).2],
        by linarith only [hr,(abs_lt.mp he).1]⟩,hv,hu⟩
    have hx := pow_le_pow_left₀ h.pos.le hd 2
    rw [sq_abs] at hx
    have hs := pow_le_pow_left₀ (sub_nonneg.mpr h₁)
      (show z.im/t-t*z.im ≤ δ by linarith only [h₀,h₂,h.pos]) 2
    linarith only [hx,hs,sq_nonneg (t*z.im+z.im/t-2*y.im),sq_nonneg δ]
  · have ha : δ ≤ y.im - t*z.im := by linarith only [h₁,h₂,h.depth,hu,h.pos]
    have hb : δ ≤ y.im - z.im/t := by linarith only [h₂,h.depth,hu,h.pos]
    linarith only [mul_le_mul ha hb h.pos.le (h.pos.le.trans ha),
      sq_nonneg (z.re-y.re),sq_nonneg δ]

theorem slice (ht : 0 < t) (ht' : t < 1) :
    ∃ σ : Slice, plane '' frontier (rectangle u v D) ⊆ σ.graph ∧
      tilt ht 0 '' (plane '' closure {z : ℂ | 0 < z.im ∧ z.im < t*max (f z.re) (g z.re)})
        ⊆ σ.graph ∧ plane '' {z : ℂ | z.im = 0} ⊆ σ.graph := by
  let W := {z : ℂ | 0 < z.im ∧ z.im < t*max (f z.re) (g z.re)}
  let A := frontier (rectangle u v D) ∪ {z : ℂ | z.im = 0}
  obtain ⟨M,hM⟩ := h.bounded
  have ha : Slice.TimeBound (tilt ht 0 '' (plane '' W)) := by
    refine ⟨max (δ/2) M,?_⟩
    rintro _ ⟨_,⟨z,⟨hz,hy⟩,rfl⟩,rfl⟩
    have hv := (div_le_iff₀ ht).mpr ((show z.im < t*max (f z.re) (g z.re) from hy).le.trans
      ((mul_le_mul_of_nonneg_left (max_le_max (h.low _) (hM _)) ht.le).trans_eq (mul_comm _ _)))
    have hq := (mul_le_of_le_one_left (show 0 < z.im from hz).le ht'.le).trans
      ((le_div_iff₀ ht).mpr (mul_le_of_le_one_right hz.le ht'.le))
    simp only [time,tilt_apply,plane,add_zero]
    exact abs_le.mpr ⟨by linarith only [hv,hq,mul_pos ht hz],
      by linarith only [hv,hq,mul_pos ht hz]⟩
  obtain ⟨ε,he,hs⟩ := h.outer_margin
  have hb : Slice.Bound (tilt ht 0 '' (plane '' W)) (plane '' A) := by
    refine Slice.bound_of_margin (K := 1/t^2) (by positivity) ha (.plane_image _)
      (lt_min he (half_pos (sq_pos_of_pos h.pos))) ?_
    rintro _ ⟨_,⟨z,⟨hz,hy⟩,rfl⟩,rfl⟩ _ ⟨y,hw,rfl⟩
    by_cases hn : y.im = 0
    · right
      have heq : tilt ht 0 (plane y) = plane y := by simp [tilt_apply,plane,hn]
      simpa only [heq] using Slice.plane_bound ht ht' 0 z y
    left
    have hw' : y ∈ frontier (rectangle u v D) := hw.resolve_right hn
    change z.im < t*max (f z.re) (g z.re) at hy
    rw [mul_max_of_nonneg _ _ ht.le] at hy
    rcases lt_max_iff.mp hy with hu|hu
    · exact (min_le_right ..).trans (h.inner_margin ht ht' hz hu.le hw' hn)
    exact (min_le_left ..).trans (hs t ht ht' z hz hu.le y hw'.1)
  obtain ⟨σ,hσ⟩ := ((Slice.tilted_bound ht ht' 0 W).union (Slice.bound_plane A) hb).slice
  obtain ⟨hp,hq⟩ := union_subset_iff.mp hσ
  exact ⟨σ,(image_mono subset_union_left).trans hq,
    image_subset_iff.mpr (image_subset_iff.mpr (closure_minimal
      (image_subset_iff.mp (image_subset_iff.mp hp))
      ((σ.closed_graph.preimage (tilt ht 0).continuous).preimage continuous_plane))),
    (image_mono subset_union_right).trans hq⟩

end UniqueCFT.Geometry.Pulse.Anchor
end
