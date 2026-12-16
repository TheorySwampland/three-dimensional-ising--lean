module

public import UniqueCFT.Geometry.Pulse.CapWindow
public import UniqueCFT.Geometry.Pulse.TubeEdge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The endpoints of both semicircles belong to the closed planar
tails. Every point of the capped channel therefore passes all rim
tests of the swept tube, including the poles. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse

open Wedge Set

variable {R L u : ℝ} {s : Rails (2*R) L} {p : Point}

theorem width_shift (R u : ℝ) : width R u = capWidth (2*R) (R-u) := by
  unfold width capWidth
  congr 1
  ring

theorem Rails.capped_exterior (hp : p ∈ s.capped) :
    p ∈ develop (closure (tailWindow (2*R) L))ᶜ := by
  rw [develop_exterior]
  exact hp.2

theorem Rails.capped_margin (hp : p ∈ s.capped) :
    |(railFrame R p).2.2| < R ∧ -width R (railFrame R p).2.2 < (railFrame R p).2.1 ∧
      (railFrame R p).2.1 < L + width R (railFrame R p).2.2 := by
  have h₁ : 0 < p.1 := pos_of_mem hp.1.1
  have h₂ : 0 < -(p.1-2*R) := pos_of_mem
    (show reflect (shiftRail (2*R) p) ∈ region (-s.k) from hp.1.2)
  have hv : otherFoot p ∈ capWindow (2*R) L := by
    rw [capWindow_eq]
    exact ⟨⟨h₁,show p.1 < 2*R by linarith only [h₂]⟩,capped_exterior hp (otherFoot_mem p)⟩
  simp only [railFrame,width_shift,sub_sub_cancel]
  exact ⟨abs_lt.mpr ⟨by linarith only [h₂],by linarith only [h₁]⟩,hv.2.2⟩

private theorem tail_boundary {z : ℂ} (hy : 0 < z.im) (hy' : z.im < 2*R)
    (he : z.re = -capWidth (2*R) z.im ∨ z.re = L + capWidth (2*R) z.im) :
    z ∈ closure (tailWindow (2*R) L) := by
  by_contra ht
  have h : z ∈ capWindow (2*R) L := by rw [capWindow_eq]; exact ⟨⟨hy,hy'⟩,ht⟩
  exact he.elim h.2.2.1.ne' h.2.2.2.ne

private theorem tail_endpoint (hR : 0 < R) (hu : u ∈ Icc (-R) R)
    (f : ℝ → ℝ) (hf : Continuous f)
    (h : ∀ v, f v = -width R v ∨ f v = L + width R v) :
    (⟨f u,R-u⟩ : ℂ) ∈ closure (tailWindow (2*R) L) := by
  let z (v : ℝ) : ℂ := ⟨f v,R-v⟩
  have hz : Continuous z := by
    have he : z = fun v => (f v : ℂ) + ((R-v : ℝ) : ℂ)*Complex.I :=
      funext fun v => (Complex.re_add_im (z v)).symm
    rw [he]; fun_prop
  have hh : Ioo (-R) R ⊆ z ⁻¹' closure (tailWindow (2*R) L) := by
    intro v hv
    refine tail_boundary (z := z v) (sub_pos.mpr hv.2)
      (show R-v < 2*R by linarith only [hv.1]) ?_
    simpa only [z,width_shift] using h v
  rw [← closure_Ioo (show -R ≠ R by linarith only [hR])] at hu
  exact closure_minimal hh (isClosed_closure.preimage hz) hu

theorem Rails.capped_left (hR : 0 < R) (hp : p ∈ s.capped) (hu : u ∈ Icc (-R) R) :
    spacelike (railFrame R p) (rim R false u) := by
  have hh := tail_endpoint (L := L) hR hu (fun v => -width R v)
    (continuous_width _).neg (fun _ => .inl rfl)
  rw [← spacelike_railFrame R,railFrame_twice]
  change spacelike p (plane ⟨-width R u,R-u⟩)
  exact of_not_not fun hn => capped_exterior hp (mem_shadow.mpr hn) hh

theorem Rails.capped_right (hR : 0 < R) (hp : p ∈ s.capped) (hu : u ∈ Icc (-R) R) :
    spacelike (railFrame R p) (cap R true L 0 0 u) := by
  have hh := tail_endpoint (L := L) hR hu (fun v => L + width R v)
    (continuous_const.add (continuous_width _)) (fun _ => .inr rfl)
  rw [← spacelike_railFrame R,railFrame_twice]
  have he : railFrame R (cap R true L 0 0 u) = plane ⟨L+width R u,R-u⟩ := by
    simp [railFrame,cap,plane,add_comm]
  rw [he]
  exact of_not_not fun hn => capped_exterior hp (mem_shadow.mpr hn) hh

end UniqueCFT.Geometry.Pulse
end
