module

public import UniqueCFT.Geometry.Polygon.Dilation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Varying the generating lengths through zero. Clipping the
coefficients gives an additive bound on the change in the core.
The disk of positive radius turns it into a dilation bound. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Polygon

open Set Real Metric
open scoped Topology

open scoped Pointwise

variable {n : ℕ} {l L r R : ℝ} {z : ℂ}

theorem core_near (hl : 0 ≤ l) (hL : l ≤ L) (hz : z ∈ core n L) :
    ∃ y ∈ core n l, dist z y ≤ ‖centerMap n‖ * (L-l) := by
  obtain ⟨x,hx,rfl⟩ := hz
  let y := fun i => max (-l) (x i)
  have hy : y ∈ Icc (fun _ => -l) 0 :=
    ⟨fun i => le_max_left _ _,fun i => max_le (neg_nonpos.mpr hl) (hx.2 i)⟩
  refine ⟨centerMap n y,⟨y,hy,rfl⟩,?_⟩
  rw [dist_eq_norm,← map_sub]
  refine ((centerMap n).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  apply (pi_norm_le_iff_of_nonneg (sub_nonneg.mpr hL)).mpr
  intro i
  have hi : -L ≤ x i := hx.1 i
  rw [Pi.sub_apply,Real.norm_eq_abs,abs_le]
  have hj : max (-l) (x i) ≤ x i + (L-l) :=
    max_le (by linarith only [hi]) (le_add_of_nonneg_right (sub_nonneg.mpr hL))
  exact ⟨by unfold y; linarith only [hj],
    (sub_nonpos.mpr (le_max_right _ _)).trans (sub_nonneg.mpr hL)⟩

theorem rounded_thicken (hl : 0 ≤ l) (hL : l ≤ L) (n : ℕ) (r : ℝ) :
    rounded n L r ⊆ rounded n l (r + ‖centerMap n‖ * (L-l)) := by
  intro z hz
  obtain ⟨x,hx,hd⟩ := mem_rounded.mp hz
  obtain ⟨y,hy,he⟩ := core_near hl hL hx
  exact mem_rounded.mpr ⟨y,hy,(dist_triangle z x y).trans_lt (add_lt_add_of_lt_of_le hd he)⟩

theorem rounded_radius_mono (h : r ≤ R) (n : ℕ) (l : ℝ) :
    rounded n l r ⊆ rounded n l R := by
  intro z hz
  obtain ⟨c,hc,hd⟩ := mem_rounded.mp hz
  exact mem_rounded.mpr ⟨c,hc,hd.trans_le h⟩

theorem radius_dilate (hl : 0 ≤ l) (hr : 0 < r) (hR : r ≤ R) (n : ℕ) :
    rounded n l R ⊆ (R/r) • rounded n l r := by
  have h := (one_le_div hr).mpr hR
  have hp := zero_lt_one.trans_le h
  intro z hz
  obtain ⟨_,⟨x,hx,rfl⟩,hd⟩ := mem_rounded.mp hz
  refine ⟨(R/r)⁻¹ • z,mem_rounded.mpr ⟨(R/r)⁻¹ • centerMap n x,?_,?_⟩,
    smul_inv_smul₀ hp.ne' _⟩
  · refine ⟨(R/r)⁻¹ • x,⟨?_,?_⟩,map_smul (centerMap n) _ _⟩
    · intro i
      change -l ≤ (R/r)⁻¹ * x i
      rw [← div_eq_inv_mul,le_div_iff₀ hp]
      rw [neg_mul]
      exact (neg_le_neg (le_mul_of_one_le_right hl h)).trans (hx.1 i)
    · exact fun i => mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hp).le (hx.2 i)
  · rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),
      ← dist_eq_norm,← div_eq_inv_mul,div_lt_iff₀ hp,mul_div_cancel₀ _ hr.ne']
    exact hd


end UniqueCFT.Geometry.Polygon
end
