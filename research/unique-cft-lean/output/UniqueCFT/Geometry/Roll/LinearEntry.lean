module

public import UniqueCFT.Geometry.Roll.Linear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact first entry for the exposed cap. The signed distance
comparison is quadratic and is strict on either side of an entry
time until the next center passes its marked point. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Roll.Linear

open Set Real Metric

variable {R κ s t h η θ : ℝ} {z : ℂ}

theorem mark_excess (R κ s θ t : ℝ) :
    dist (mark R κ s θ) (t:ℂ)^2 - live R κ t^2 =
      (s-t)*(2*live R κ s*(sin θ-κ) + (1-κ^2)*(s-t)) := by
  rw [mark_sq,live_shift R κ s t]
  ring

namespace Run

variable (g : Run R κ h)
include g

theorem mark_late (hs : s ∈ Icc 0 h) (hθ : κ < sin θ) (ht : t ≤ s) :
    live R κ t ≤ dist (mark R κ s θ) (t:ℂ) := by
  have he := mul_nonneg (sub_nonneg.mpr ht) (add_nonneg
    (mul_nonneg (mul_nonneg zero_le_two (g.pos hs).le) (sub_nonneg.mpr hθ.le))
    (mul_nonneg (sub_nonneg.mpr g.slope_sq.le) (sub_nonneg.mpr ht)))
  exact le_of_sq_le_sq (sub_nonneg.mp ((mark_excess R κ s θ t).symm ▸ he)) dist_nonneg

theorem mark_out (hs : s ∈ Icc 0 h) (hθ : κ < sin θ) :
    mark R κ s θ ∉ swept R κ s := by
  rintro ⟨t,ht,he⟩
  exact he.not_ge (g.mark_late hs hθ ht.2)

theorem mark_outside (hs : s ∈ Ioo 0 h) (hθ : κ < sin θ) :
    R < ‖mark R κ s θ‖ := by
  have hp := mul_pos (g.pos (Ioo_subset_Icc_self hs)) (sub_pos.mpr hθ)
  have he := mul_pos hs.1 (add_pos (mul_pos two_pos hp)
    (mul_pos (sub_pos.mpr g.slope_sq) hs.1))
  rw [← mul_assoc 2] at he
  have ht := mark_excess R κ s θ 0
  simp only [Complex.ofReal_zero,dist_zero_right,sub_zero,
    show live R κ 0 = R by simp [live]] at ht
  exact (sq_lt_sq₀ g.initial.le (norm_nonneg _)).mp (by linarith only [he,ht])

theorem mark_enters (hs : s ∈ Icc 0 h) (hθ : κ < sin θ) (hlt : s < t) (hu : t ≤ h) :
    mark R κ s θ ∈ swept R κ t := by
  let ε := min (t-s) (live R κ s*(sin θ-κ))
  have h₀ : 0 < ε := lt_min (sub_pos.mpr hlt) (mul_pos (g.pos hs) (sub_pos.mpr hθ))
  have ha : ε ≤ t-s := min_le_left _ _
  have hb : ε ≤ live R κ s*(sin θ-κ) := min_le_right _ _
  have hv : s+ε ∈ Icc 0 t := ⟨add_nonneg hs.1 h₀.le,by linarith only [ha]⟩
  refine ⟨s+ε,hv,?_⟩
  rw [← sq_lt_sq₀ dist_nonneg (g.pos (Icc_subset_Icc_right hu hv)).le,
    ← sub_neg,mark_excess]
  refine mul_neg_of_neg_of_pos (by linarith only [h₀]) ?_
  linarith only [hb,h₀,mul_nonneg (sq_nonneg κ) h₀.le]

theorem region_wing (hη : 0 < η) : region R κ h η ⊆ wing R κ h := by
  rintro _ ⟨⟨s,θ⟩,⟨hs,hθ⟩,rfl⟩
  have ht := (lt_add_of_pos_right κ hη).trans hθ.2
  exact ⟨g.mark_enters (Ioo_subset_Icc_self hs) ht hs.2 le_rfl,
    fun hh => (g.mark_out (Ioo_subset_Icc_self hs) ht) (initial_disk hs.1.le hh)⟩

end Run
end UniqueCFT.Geometry.Roll.Linear
end
