module

public import UniqueCFT.Geometry.Collar.Radius
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A transverse angular gap for the two wings of a disk.
The auxiliary scale can be selected after the physical disk and the
gap are fixed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Collar.Band

open Set Filter
open scoped Topology

structure AcrossDisk (r t u ρ : ℝ) (U V : Set ℂ) : Prop where
  left : ∀ z ∈ U, r ≤ ‖z‖ ∧ ‖z‖ ≤ 20*r ∧ 2*ρ ≤ across t u z
  right : ∀ z ∈ V, r ≤ ‖z‖ ∧ ‖z‖ ≤ 20*r ∧ across t u z ≤ -(2*ρ)

variable {s r t η u ρ σ : ℝ} {U V : Set ℂ}

theorem AcrossDisk.weaken (h : AcrossDisk r t u ρ U V) (hs : σ ≤ ρ) :
    AcrossDisk r t u σ U V := by
  constructor
  · intro z hz
    obtain ⟨a,b,c⟩ := h.left _ hz
    exact ⟨a,b,by linarith only [hs,c]⟩
  intro z hz
  obtain ⟨a,b,c⟩ := h.right _ hz
  exact ⟨a,b,by linarith only [hs,c]⟩

namespace Sector
variable (g : Sector t u)
include g

theorem t_lt : t < 1 := by nlinarith only [g.unit,sq_pos_of_pos g.vertical]

theorem make_size (h : Valid s r t η) (hs : r-ρ/2 ≤ s) (hp : 0 < ρ)
    (ht : 64*ρ ≤ u*r) (ha : 64*ρ ≤ η*r) :
    Size s r t η u ρ (ρ^2/(64*r)) := by
  have hr := h.pos
  have hm : 64*ρ ≤ r := ht.trans (mul_le_of_le_one_left hr.le g.u_le)
  have hb : 64*(ρ^2/(64*r)) ≤ ρ := by
    field_simp
    linarith only [hm,hp]
  exact ⟨h,g,hp,by positivity,by linarith only [hb,hs,hp],ht,ha,hb,by field_simp; exact le_rfl⟩

theorem outer_size (hr : 0 < r) (hp : 0 < ρ)
    (ht : 64*ρ ≤ u*r) (ha : 128*ρ ≤ (1-t)*r) :
    Size (r-ρ/2) r t ((1-t)/2) u ρ (ρ^2/(64*r)) := by
  have hm : 64*ρ ≤ r := ht.trans (mul_le_of_le_one_left hr.le g.u_le)
  refine g.make_size ⟨?_,?_,?_,?_,?_⟩ le_rfl hp ht ?_
  all_goals linarith only [hm,hp,g.horizontal,g.t_lt,ha]

theorem eventually_outer (hr : 0 < r) :
    ∀ᶠ ρ in 𝓝[>] 0, Size (r-ρ/2) r t ((1-t)/2) u ρ (ρ^2/(64*r)) := by
  filter_upwards [Ioc_mem_nhdsGT (div_pos (mul_pos g.vertical hr) (by norm_num : (0:ℝ)<64)),
    Ioc_mem_nhdsGT (div_pos (mul_pos (sub_pos.mpr g.t_lt) hr) (by norm_num : (0:ℝ)<128))]
    with ρ ht ha
  exact g.outer_size hr ht.1 (by linarith only [ht.2]) (by linarith only [ha.2])

end Sector
end UniqueCFT.Geometry.Collar.Band
end
