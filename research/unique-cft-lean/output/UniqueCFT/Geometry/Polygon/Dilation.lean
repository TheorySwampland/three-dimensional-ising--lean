module

public import UniqueCFT.Geometry.Polygon.Table
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Uniform control of all intermediate polygons by a dilation of
the initial body. The comparison persists after extending the bodies
by the same horizontal segment. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Polygon

open Set Real Metric
open scoped Topology
open scoped Pointwise
variable {n : ℕ} {r l h a t : ℝ} {A B : Set ℂ}

theorem extend_dilate (ha : 1 ≤ a) (h : B ⊆ a • A) (t : ℝ) :
    extend B 0 t ⊆ a • extend A 0 t := by
  have hp := zero_lt_one.trans_le ha
  rintro z ⟨s,hs,hz⟩
  obtain ⟨w,hw,he⟩ := h hz
  have hs' : s/a ∈ Icc 0 t :=
    ⟨div_nonneg hs.1 hp.le,(div_le_self hs.1 ha).trans hs.2⟩
  refine ⟨w + ((s/a:ℝ):ℂ),⟨s/a,hs',by simpa using hw⟩,?_⟩
  dsimp only at he ⊢
  rw [smul_add,he,Complex.real_smul,← Complex.ofReal_mul,mul_div_cancel₀ _ hp.ne',
    sub_add_cancel]

theorem rounded_dilate (ha : 1 ≤ a) (n : ℕ) (r l : ℝ) :
    rounded n (a*l) r ⊆ a • rounded n l r := by
  have hp := zero_lt_one.trans_le ha
  intro z hz
  obtain ⟨c,⟨x,hx,rfl⟩,hd⟩ := mem_rounded.mp hz
  refine ⟨a⁻¹ • z,mem_rounded.mpr ⟨a⁻¹ • centerMap n x,?_,?_⟩,smul_inv_smul₀ hp.ne' _⟩
  · refine ⟨a⁻¹ • x,⟨?_,?_⟩,map_smul (centerMap n) _ _⟩
    · intro i
      change -l ≤ a⁻¹ * x i
      rw [← div_eq_inv_mul,le_div_iff₀ hp]
      have hh : -(a*l) ≤ x i := hx.1 i
      linarith only [hh]
    · exact fun i => mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hp).le (hx.2 i)
  · rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp),
      ← dist_eq_norm, ← div_eq_inv_mul]
    exact (div_le_self dist_nonneg ha).trans_lt hd

theorem partial_dilate (hl : 0 < l) (hh : 0 ≤ h) (n k : ℕ) (r : ℝ) :
    partialBody n k l h r ⊆ ((l+h)/l) • rounded n l r := by
  have he := rounded_dilate ((one_le_div hl).mpr (le_add_of_nonneg_right hh)) n r l
  rw [div_mul_cancel₀ _ hl.ne'] at he
  exact (partial_bounds n k l r hh).2.trans he

theorem partial_extend_dilate (hl : 0 < l) (hh : 0 ≤ h) (n k : ℕ) (r t : ℝ) :
    extend (partialBody n k l h r) 0 t ⊆ ((l+h)/l) • extend (rounded n l r) 0 t :=
  extend_dilate ((one_le_div hl).mpr (le_add_of_nonneg_right hh))
    (partial_dilate hl hh n k r) t

end UniqueCFT.Geometry.Polygon
end
