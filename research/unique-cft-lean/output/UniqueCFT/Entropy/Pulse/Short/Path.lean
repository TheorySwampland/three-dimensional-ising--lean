module

public import UniqueCFT.Geometry.Pulse.Short.Clear
public import UniqueCFT.Entropy.Pulse.Guarded
public import UniqueCFT.Geometry.Wedge.Plane
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The exact pulsed transverse coordinates satisfy the moving-rail
requirements with the instantaneous speed margin. No approximation
of the pulse by a constant-speed path is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Short

open Geometry.Wedge Geometry.Pulse Geometry.Pulse.Short PulseWord Set

variable {R h τ k ε m : ℝ} {w : Path} {F : Profile} (s : Speed R h τ k)

/-- The only requirements on an inserted packet. -/
structure Packet (s : Speed R h τ k) (w : Path) (m : ℝ) (F : Profile)
    (i : Rails (2*R) (duration h w)) : Prop where
  straight : Path.Straight w
  positive : 0 < m
  width : m ≤ τ*h
  zero : ∀ x, depth (duration h w) x ≤ m → F x = 0
  slope : Slope F 1
  small : ∀ x, F x ≤ R/8
  top : ∀ x, i.g x = s.upperProfile w x + F x
  bottom : ∀ x, i.k x = s.lowerProfile w x

namespace Packet

variable {s} {i : Rails (2*R) (duration h w)}

theorem empty (s : Speed R h τ k) (hw : Path.Straight w) :
    Packet s w (τ*h) 0 (s.rails hw) :=
  ⟨hw,mul_pos s.shoulder s.step,le_rfl,fun _ _ => rfl,
    fun _ _ => by simp,fun _ => div_nonneg s.radius.le (by norm_num),
    fun x => (add_zero _).symm,fun _ => rfl⟩

theorem end_data (d : Packet s w m F i) {x : ℝ} (hx : depth (duration h w) x ≤ m) :
    pathBend h τ k w x = 0 ∧ s.upperProfile w x = 0 ∧ s.lowerProfile w x = 2*R := by
  rcases min_le_iff.mp (hx.trans d.width) with h₁ | h₂
  · exact ⟨(before k w s.step s.shoulder s.short h₁).1,s.profiles_before w h₁⟩
  have hy : duration h w - τ*(h : ℝ) ≤ x := by linarith
  refine ⟨?_,s.profiles_after d.straight hy⟩
  obtain ⟨n,hn⟩ := d.straight
  rw [(after k w s.step s.shoulder s.short hy).1]
  simp [endBend,Path.coords,hn,Path.horizontal]

private theorem position_data (d : Packet s w m F i) {u : ℝ} (hu : |u| ≤ R)
    {x : ℝ} (hx : depth (duration h w) x ≤ m) :
    (s.position w hu).symm x = x := by
  have he : s.position w hu x = x := by
    rw [Speed.position_apply,(d.end_data hx).1,mul_zero,add_zero]
  exact (s.position w hu).symm_apply_eq.mpr he.symm

theorem rate (s : Speed R h τ k) (he : ε = 1-R*|k|) :
    |k|/(1-R*|k|) ≤ 2/(2*R*ε) := by
  have hp := sub_pos.mpr s.subluminal
  rw [he,div_le_div_iff₀ hp (mul_pos (mul_pos two_pos s.radius) hp)]
  linarith only [mul_le_mul_of_nonneg_right s.subluminal.le hp.le]

def build (d : Packet s w m F i) (he : ε = 1-R*|k|) {u : ℝ} (hu : |u| ≤ R)
    {g : Profile} (hz : ∀ y, depth (duration h w) y ≤ m → g y = 0)
    (b : ℝ → ℝ) (hb : ∀ y, pathBend h τ k w y = 0 → b y = 0)
    (ht : ∀ x y, |g y - g x - 2*b ((s.position w hu).symm x)*(y-x)| ≤
      2/(2*R*ε)*(y-x)^2 + |y-x|) :
    Track (2*R) (duration h w) ε m g where
  coord := s.position w hu
  diameter := mul_pos two_pos s.radius
  fraction := he.symm ▸ sub_pos.mpr s.subluminal
  slow := he.trans_le (sub_le_self _ (mul_nonneg s.radius.le (abs_nonneg _)))
  shoulder := d.positive
  stationary := hz
  start := s.position_before w hu (mul_pos s.shoulder s.step).le
  finish := s.position_after d.straight hu (sub_le_self _ (mul_pos s.shoulder s.step).le)
  bounds {p q} hp := by
    obtain ⟨h₁,h₂⟩ := s.position_bounds w hu hp
    rw [he]
    exact ⟨h₁,h₂.trans (mul_le_mul_of_nonneg_right (by linarith only [s.subluminal])
      (sub_nonneg.mpr hp))⟩
  tangent x := ⟨_,ht x⟩
  remote x y hy := by
    have hx : depth (duration h w) y ≤ m := by
      unfold depth
      rcases not_and_or.mp hy with h | h
      · exact min_le_of_left_le (le_trans (le_of_not_gt h) d.positive.le)
      · exact min_le_of_right_le (by linarith only [h,d.positive])
    have hh := ht y x
    rw [d.position_data hu hx,hb y (d.end_data hx).1,hz _ hx,mul_zero,zero_mul,
      sub_zero,sub_zero,abs_sub_comm,sub_sq_comm] at hh
    exact hh

def tracks (d : Packet s w m F i) (he : ε = 1-R*|k|) : Tracks i ε m where
  top := d.build he (abs_of_pos s.radius).le (fun y hy => by
    rw [d.top,(d.end_data hy).2.1,d.zero y hy,add_zero])
    (pathBend h τ k w) (fun _ h => h) (fun x y => by
      have h₁ := (s.upper_error w x y).trans (mul_le_mul_of_nonneg_right (rate s he) (sq_nonneg _))
      have h₂ := d.slope y x
      rw [abs_sub_comm (F x),one_mul] at h₂
      rw [d.top,d.top]
      change |s.upperProfile w y + F y - (s.upperProfile w x + F x) -
        2 * pathBend _ _ _ _ ((s.top w).symm x) * (y-x)| ≤ _
      exact abs_le.mpr ⟨by linarith only [(abs_le.mp h₁).1,(abs_le.mp h₂).1],
        by linarith only [(abs_le.mp h₁).2,(abs_le.mp h₂).2]⟩)
  bottom := d.build he (u := -R) (by rw [abs_neg,abs_of_pos s.radius]) (fun y hy => by
    rw [Rails.swap_g,Layer.lower,d.bottom,(d.end_data hy).2.2,sub_self])
    (fun x => -pathBend h τ k w x) (fun _ h => neg_eq_zero.mpr h) (fun x y => by
      have h₁ := (s.lower_error w x y).trans (mul_le_mul_of_nonneg_right (rate s he) (sq_nonneg _))
      change |(2*R-i.k y) - (2*R-i.k x) - 2 * -pathBend h τ k w ((s.bottom w).symm x) * (y-x)| ≤ _
      rw [d.bottom,d.bottom]
      exact abs_le.mpr ⟨by linarith only [(abs_le.mp h₁).2,abs_nonneg (y-x)],
        by linarith only [(abs_le.mp h₁).1,abs_nonneg (y-x)]⟩)
  gap p q := by
    change _ ≤ i.k (s.bottom w q) - i.g (s.top w p) +
      (s.top w p-s.bottom w q)^2/(2*R)
    have hh := ridge_lower s.radius (hasDerivAt_pathDrift h τ k w)
      (fun p q => pathBend_sub_le k w p q s.step s.shoulder s.short) p q
    have hp := mul_nonneg (sub_nonneg.mpr s.subluminal.le)
      (mul_nonneg (sq_nonneg R) (sq_nonneg (pathBend h τ k w p-pathBend h τ k w q)))
    rw [d.bottom,d.top,Speed.upperProfile_top,Speed.lowerProfile_bottom,he]
    have hf := d.small (s.top w p)
    rw [Speed.top_apply] at hf
    rw [Speed.top_apply,Speed.bottom_apply]
    have ha := mul_pos two_pos s.radius
    apply le_of_mul_le_mul_right _ ha
    rw [add_mul,add_mul _ (_ / (2*R)),div_mul_cancel₀ _ ha.ne',div_mul_cancel₀ _ ha.ne']
    unfold ridgeExcess at hh
    linarith only [hh,hp,mul_le_mul_of_nonneg_left hf s.radius.le,sq_nonneg R]

end Packet
end UniqueCFT.Entropy.Pulse.Short
end
