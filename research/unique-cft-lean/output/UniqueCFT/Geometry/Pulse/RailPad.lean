module

public import UniqueCFT.Geometry.Pulse.RailGuard
import Mathlib.Tactic.Linarith

/-! Translating a pair of rails into a longer interval leaves the
separation margin and the two stationary shoulders intact. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.Rails

open Set Wedge

variable {a L t : ℝ} {s : Rails a L}

theorem pad_out (ht : 0 ≤ t) {x : ℝ} (hx : x ∉ Ioo 0 (L+t+t)) :
    x-t ∉ Ioo 0 L :=
  fun h => hx ⟨by linarith only [h.1,ht],by linarith only [h.2,ht]⟩

def pad (s : Rails a L) (ht : 0 ≤ t) : Rails a (L+t+t) where
  g x := s.g (x - t)
  k x := s.k (x - t)
  pos := s.pos
  length := add_nonneg (add_nonneg s.length ht) ht
  g_cont := s.g_cont.comp (continuous_id.sub continuous_const)
  k_cont := s.k_cont.comp (continuous_id.sub continuous_const)
  g_out x hx := s.g_out _ (pad_out ht hx)
  k_out x hx := s.k_out _ (pad_out ht hx)
  gap := by
    obtain ⟨δ,hδ,hd⟩ := s.gap
    refine ⟨δ,hδ,fun x y => ?_⟩
    simpa only [sub_sub_sub_cancel_right] using hd (x-t) (y-t)

theorem Guarded.pad (h : s.Guarded) (ht : 0 ≤ t) : (s.pad ht).Guarded := by
  obtain ⟨C,hC⟩ := h.upper
  obtain ⟨D,hD⟩ := h.lower
  obtain ⟨ε,hε,he⟩ := h.near
  refine ⟨⟨C,fun x y => ?_⟩,⟨D,fun x y => ?_⟩,ε,hε,fun x hx => ?_⟩
  · simpa only [Rails.pad,sub_sub_sub_cancel_right] using hC (x-t) (y-t)
  · simpa only [Rails.pad,sub_sub_sub_cancel_right] using hD (x-t) (y-t)
  · exact he (x-t) (hx.imp (fun hb => by linarith only [ht,hb])
      (fun hb => by linarith only [ht,hb]))

end UniqueCFT.Geometry.Pulse.Rails
end
