module

public import UniqueCFT.Geometry.Pulse.Short.Platform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A bounded majorant coinciding with an affine line on a uniform interval. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.Short

open Wedge Set

variable {a L C ρ s x B : ℝ} {i : Rails a L}

theorem width_le (hc : 1 ≤ C) : width C ≤ 1 / (2*C) := by
  have h : 0 < C := zero_lt_one.trans_le hc
  unfold width
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [hc]

theorem width_small (hc : 1 ≤ C) (hr : 0 < ρ) : width C * ρ ≤ ρ / C := by
  have h : 0 < C := zero_lt_one.trans_le hc
  calc
    _ ≤ 1 / (2*C) * ρ := mul_le_mul_of_nonneg_right (width_le hc) hr.le
    _ = ρ/C/2 := by ring
    _ ≤ ρ/C := (half_le_self (div_pos hr h).le)

theorem tangent_small (hc : 1 ≤ C) (hr : 0 < ρ) (hs : 0 < s)
    {y : ℝ} (hy : |y| ≤ width C * ρ) :
    C*s*(|y|/ρ + (y/ρ)^2) < s/(4*C) := by
  have h : 0 < C := zero_lt_one.trans_le hc
  have hx : |y|/ρ ≤ width C := (div_le_iff₀ hr).mpr hy
  have ho : width C ≤ 1 := (width_le hc).trans ((div_le_one (by positivity)).mpr
    (by linarith only [hc]))
  have ht : (y/ρ)^2 ≤ |y|/ρ := by
    have ht := mul_le_mul_of_nonneg_left (hx.trans ho) (by positivity : 0 ≤ |y|/ρ)
    rw [← sq,div_pow,sq_abs,← div_pow,mul_one] at ht
    exact ht
  refine (mul_le_mul_of_nonneg_left
    (show |y|/ρ + (y/ρ)^2 ≤ 2 * width C by linarith only [hx,ht]) (mul_pos h hs).le).trans_lt ?_
  unfold width
  field_simp
  linarith only [hs]

private def ramp (C ρ s x y : ℝ) :=
  min (s/(2*C)) (max 0 ((ρ/C - |y-x|)*(s/ρ)))

private theorem ramp_top (hc : 1 ≤ C) (hr : 0 < ρ) (hs : 0 < s)
    {y : ℝ} (hy : |y| ≤ width C * ρ) : ramp C ρ s x (y+x) = s/(2*C) := by
  have h : 0 < C := zero_lt_one.trans_le hc
  rw [ramp,add_sub_cancel_right]
  apply min_eq_left
  apply le_trans _ (le_max_right _ _)
  have he := hy.trans (mul_le_mul_of_nonneg_right (width_le hc) hr.le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (sub_le_sub_left he _) (div_pos hs hr).le)
  exact le_of_eq (by field_simp; ring)

theorem Room.platform_of_frame (r : Room i C ρ s x) (hB : FrameBound i C ρ s x B) :
    ∃ p : Platform i C ρ s x, p.B = B := by
  have hc := r.constant
  have hr := r.width
  have hs := r.height
  have h : 0 < C := zero_lt_one.trans_le hc
  let l : ℝ → ℝ := fun y => i.g x + 2*B*(y-x) + s/(4*C)
  let g : ℝ → ℝ := i.g
  let d : ℝ → ℝ := fun y => min (ramp C ρ s x y) (max 0 (l y - g y))
  have hd : Continuous d := by
    have hg : Continuous g := i.g_cont
    unfold d l ramp
    fun_prop
  have hd₀ (y : ℝ) : 0 ≤ d y :=
    le_min (le_min (by positivity) (le_max_left _ _)) (le_max_left _ _)
  have hd₁ (y : ℝ) : d y ≤ s/(2*C) :=
    (min_le_left _ _).trans (min_le_left _ _)
  refine ⟨⟨r,B,hB,fun y => i.g y + d y,i.g_cont.add hd,?_,
    fun y => le_add_of_nonneg_right (hd₀ y),?_,?_,?_⟩,rfl⟩
  · obtain ⟨M,hM⟩ := i.bounded_g
    refine ⟨M+s/(2*C), fun y => (abs_add_le _ _).trans (add_le_add (hM y) ?_)⟩
    rw [abs_of_nonneg (hd₀ y)]
    exact hd₁ y
  · intro y
    rw [add_sub_cancel_left]
    exact hd₁ y
  · intro y hy
    by_contra! he
    have hn := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he.le) (div_pos hs hr).le
    have hz : d y = 0 := (le_trans (min_le_left _ _) (le_trans (min_le_right _ _)
      (max_le le_rfl hn))).antisymm (hd₀ y)
    exact hy (by rw [hz,add_zero])
  · intro y hy
    have ht := hB.tangent (y+x)
    rw [add_sub_cancel_right] at ht
    obtain ⟨hu,hv⟩ := abs_lt.mp (ht.trans_lt (tangent_small hc hr hs hy))
    have hu' : 0 ≤ l (y+x) - g (y+x) := by
      simp only [l,g,add_sub_cancel_right]
      linarith only [hv]
    have hv' : l (y+x) - g (y+x) ≤ s/(2*C) := by
      simp only [l,g,add_sub_cancel_right]
      linarith only [hu,show s/(2*C) = 2*(s/(4*C)) by ring]
    unfold d
    rw [ramp_top hc hr hs hy,max_eq_right hu',min_eq_right hv']
    simp only [l,g,add_sub_cancel_right,add_sub_cancel]

theorem Room.platform (r : Room i C ρ s x) : Nonempty (Platform i C ρ s x) := by
  obtain ⟨_,hB⟩ := r.frame
  obtain ⟨p,_⟩ := r.platform_of_frame hB
  exact ⟨p⟩

end UniqueCFT.Geometry.Pulse.Short
end
