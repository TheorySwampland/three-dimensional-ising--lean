module

public import UniqueCFT.Geometry.Sector.Transfer.Gain
import Mathlib.Tactic.Linarith

/-! Recover a positive parabola by cutting it at increasing constant
heights. An expanding flat central interval gives a lower estimate
without a continuity assumption for decreasing families of open sets. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Sector.Transfer

open Cone Filter Wedge
open scoped Topology

variable {c t : ℝ} (hc : 0 < c) (ht : 0 < t) (z : ℝ) {H : Profile → ℝ}

/-- Symmetric changes at increasing angular radii. -/
def expanding (n : ℕ) : Panel := ⟨c,t,z,(n:ℝ)+1,1,hc,ht,by positivity,Or.inl rfl⟩

include hc ht

theorem eventually_flat (R : ℝ) :
    ∀ᶠ n in atTop, ∀ y : ℝ, |y| ≤ R → (expanding hc ht z n).both y = c := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (2*(R + |z|)))] with n hn
  intro y hy
  apply (expanding hc ht z n).both_flat
  change |y-z| ≤ ((n:ℝ)+1)/2
  linarith only [hy,hn,abs_sub y z]

theorem clipped_of_exhaustion (h : ProfileValue Level.bounded H)
    (hl : ∀ᶠ n in atTop, H (parabola t z c) ≤ H (clip (parabola t z c) n))
    (he : Tendsto (fun n => H (expanding hc ht z n).both) atTop (𝓝 (H (const c))))
    (hg : ∀ m, ∀ᶠ n in atTop,
      H (clip (expanding hc ht z m).both n) - H (clip (parabola t z c) n) =
        H (expanding hc ht z m).both - H (parabola t z c)) :
    Clipped H (parabola t z c) := by
  have hb : const c ∈ Level.bounded :=
    ⟨continuous_const,c,c,hc,fun _ => ⟨le_rfl,le_rfl⟩⟩
  apply tendsto_order.mpr
  constructor
  · intro x hx
    exact hl.mono fun n hn => hx.trans_le hn
  intro x hx
  have ht' : H (const c) - (x - H (parabola t z c)) < H (const c) :=
    sub_lt_self _ (sub_pos.mpr hx)
  obtain ⟨m,hm⟩ := (he.eventually_const_lt ht').exists
  filter_upwards [hg m,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop c)] with n hn hn'
  have hu : const c ≤ clip (expanding hc ht z m).both n := fun y =>
    le_min ((expanding hc ht z m).both_lower y) (hn'.trans (le_add_of_nonneg_right one_pos.le))
  have hv := h.mono hb (clip_mem (expanding hc ht z m).both_below n) hu
  linarith only [hn,hm,hv]

end UniqueCFT.Geometry.Sector.Transfer
end
