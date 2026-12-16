module

public import UniqueCFT.Geometry.Pulse.TiltPanel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Nested strips for repairing a bounded part of a seam

The normal height and horizontal expansion can be chosen arbitrarily
small, by first fixing the tolerance of a physical neighborhood and
then taking a sufficiently shallow boost. Two expansions suffice to
control the localized test graph and the annulus graph separately.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.Rails

open Wedge Metric Set Filter
open scoped Topology

variable {a L b c d r t M : ℝ} {s : Rails a L} {U : Set Point}

/-- Quantitative constraints on the aperture of a shallow frame. -/
structure WindowScale (s : Rails a L) (d r t M : ℝ) : Prop where
  height : ∀ x, r*(s.g x-d)/2 ≤ M
  nonneg : 0 ≤ M
  narrow : 2*M < t
  oscillation : ∀ x y, |x-y| ≤ M → |s.g x-s.g y| < t

theorem Guarded.window_scale (hs : s.Guarded) (hd : ∀ x, d ≤ s.g x)
    (ho : IsOpen U) (hu : ∀ x ∈ Icc b c, ∀ y ∈ Icc d (s.g x), (0,x,y) ∈ U) :
    ∃ t : ℝ, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ (hr : 0 < r) (M : ℝ), s.WindowScale d r t M ∧
      tilt hr d '' develop (s.strip b c d r (4*t)) ⊆ U := by
  obtain ⟨ε,hε,he⟩ := panel_neighborhood ho hu
  obtain ⟨B,hB⟩ := s.bounded_g
  obtain ⟨C,hC⟩ := hs.upper
  let t := ε/4
  have ht : 0 < t := by unfold t; linarith
  let m := fun r : ℝ => r*(B-d)/2
  have hm : d ≤ B := (hd 0).trans ((le_abs_self _).trans (hB _))
  have h : IsOpen {r : ℝ | r < 1 ∧ r^2*(B-d+ε) < ε ∧
      2*m r < t ∧ |C| * m r < t} := by
    unfold m
    simp only [ofPred_and]
    repeat' first | apply IsOpen.inter | exact isOpen_lt (by fun_prop) (by fun_prop)
  have h₀ : (0 : ℝ) ∈ {r : ℝ | r < 1 ∧ r^2*(B-d+ε) < ε ∧
      2*m r < t ∧ |C| * m r < t} := by simp [m,hε,ht]
  refine ⟨t,?_⟩
  filter_upwards [self_mem_nhdsWithin, (h.eventually_mem h₀).filter_mono
    (nhdsWithin_le_nhds (s := Ioi 0))] with r hr hv
  obtain ⟨hr',hq,hw,hw'⟩ := hv
  change 0 < r at hr
  refine ⟨hr,m r,⟨?_,div_nonneg (mul_nonneg hr.le (sub_nonneg.mpr hm)) zero_le_two,hw,?_⟩,?_⟩
  · intro x
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by linarith only [(le_abs_self _).trans (hB x)]) hr.le) zero_le_two
  · intro x y hy
    exact (hC x y).trans_lt ((mul_le_mul (le_abs_self _) hy
      (abs_nonneg _) (abs_nonneg _)).trans_lt hw')
  · rw [show 4*t = ε by unfold t; ring]
    refine (strip_inside hr hε ?_ hr'.le).trans he
    intro x
    exact (mul_le_mul_of_nonneg_left
      (by linarith only [(le_abs_self _).trans (hB x)] : s.g x-d+ε ≤ B-d+ε)
      (sq_nonneg r)).trans hq.le

namespace WindowScale

variable (h : s.WindowScale d r t M) (hr : 0 < r) (hd : ∀ x, d ≤ s.g x)

include h in
theorem pos : 0 < t := (mul_nonneg zero_le_two h.nonneg).trans_lt h.narrow

include h hr hd

theorem projection {x : ℝ} (hx : x ∈ Icc b c) :
    (tilt hr d).symm (0,x,s.g x) ∈ develop (s.strip b c d r t) := by
  intro z hz
  obtain ⟨hw,hl,hu⟩ := tilt_shadow hr (hd x) hz
  have h₁ := hw.trans (h.height _)
  have h₂ := (abs_lt.mp (h.oscillation x z.re (by rwa [abs_sub_comm]))).2
  have h₃ : M < t := by linarith only [h.nonneg,h.narrow]
  exact ⟨by linarith only [hx.1,(abs_le.mp h₁).1,h₃],
    by linarith only [hx.2,(abs_le.mp h₁).2,h₃],by linarith only [hl,h.pos],
    by linarith only [hu,h₂]⟩

theorem nearby {u v : ℝ} (h₁ : t ≤ v) (h₂ : u + t ≤ v)
    (x : ℝ) (z : ℂ) (hz : z ∈ shadow ((tilt hr d).symm (0,x,s.g x)))
    (y : ℂ) (hy : y ∈ closure (s.strip b c d r u)) (hzy : dist z y ≤ 2*M) :
    z ∈ s.strip b c d r v := by
  obtain ⟨hw,hl,hu⟩ := tilt_shadow hr (hd x) hz
  have hx := hw.trans (h.height _)
  have hm := (abs_lt.mp (h.oscillation x z.re (by rwa [abs_sub_comm]))).2
  have hh : |z.re-y.re| < t := by
    rw [dist_eq_norm] at hzy
    exact (Complex.abs_re_le_norm _).trans_lt (hzy.trans_lt h.narrow)
  obtain ⟨h₃,h₄,_,_⟩ := s.closure_strip _ _ _ _ _ hy
  exact ⟨by linarith only [h₃,(abs_lt.mp hh).1,h₂],
    by linarith only [h₄,(abs_lt.mp hh).2,h₂],by linarith only [hl,h.pos,h₁],
    by linarith only [hu,hm,h₁]⟩

end WindowScale
end UniqueCFT.Geometry.Pulse.Rails
end
