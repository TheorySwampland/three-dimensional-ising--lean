module

public import UniqueCFT.Geometry.Wedge.Shear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Profile transport from the parabolic family

A positive quadratic can be added exactly to an arbitrary admissible
profile. This implies a one-sided inclusion for two general profiles.
Duality will give the other inclusion.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Wedge

private theorem subtract_parabola {a b : ℝ} (hab : b < a) (x y d e : ℝ) :
    ∃ r, IsParabola r ∧ parabola a x d = r + parabola b y e := by
  have hn := (sub_pos.mpr hab).ne'
  refine ⟨_, ⟨a-b, (a*x-b*y)/(a-b), d-e-a*b*(x-y)^2/(a-b), sub_pos.mpr hab, rfl⟩, ?_⟩
  funext z
  simp only [Pi.add_apply, parabola]
  field_simp
  ring

variable {f g r s : Profile}

/-- Cofinality with a prescribed positive parabola as a summand. -/
theorem exists_parabola_add {p : Point} (hf : Allowed f) (hr : IsParabola r)
    (hp : p ∈ region (f+r)) :
    ∃ s, IsParabola s ∧ f ≤ s ∧ p ∈ region (s+r) := by
  obtain ⟨b, y, e, hb, rfl⟩ := hr
  obtain ⟨u, hu, he⟩ := earlier hp
  obtain ⟨k, hk⟩ := hf.lower
  let z : Point := (p.1+u, p.2.1, p.2.2-u)
  have hz : z ∈ region (parabola b y (k+e)) := by
    refine region_anti (g := f + parabola b y e) ?_ he
    intro t
    simp only [Pi.add_apply, parabola]
    linarith only [hk t]
  rw [region_parabola hb] at hz
  have hq : 0 < z.1 := hz.1
  have ha : b < z.1⁻¹ := by
    have hh := one_div_lt_one_div_of_lt hq (show z.1 < b⁻¹ from hz.2.1)
    simpa only [one_div, inv_inv] using hh
  obtain ⟨s, hs, hsplit⟩ := subtract_parabola ha z.2.1 y z.2.2 e
  have hc : cover z = s + parabola b y e := (cover_eq _).trans hsplit
  refine ⟨s, hs, ?_, ?_⟩
  · have hh : f + parabola b y e ≤ cover z := le_cover he
    rw [hc] at hh
    exact fun t => le_of_add_le_add_right (a := parabola b y e t) (hh t)
  · rw [← hc]
    exact future_subset _ (mem_future_earlier (pos_of_mem hp) hu)

namespace System

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : System H)

theorem parabolic_product (hr : IsParabola r) (hs : IsParabola s) :
    S.flow (r+s) 1 = S.flow r 1 * S.flow s 1 := by
  obtain ⟨a, x, d, ha, rfl⟩ := hr
  obtain ⟨b, y, e, hb, rfl⟩ := hs
  have hp := add_pos ha hb
  rw [parabola_sum ha hb, S.normal_form hp, S.normal_form ha, S.normal_form hb,
    S.apex_law.normal_mul]
  congr 1 <;> field_simp <;> ring

theorem parabolic_pair (hr : IsParabola r) (hs : IsParabola s) :
    conjugate (S.flow r 1) (S.net.cut s) = S.net.cut (s+r) := by
  rw [← (S.path hs.allowed).move, ← conjugate_mul, ← S.parabolic_product hr hs,
    (S.path (hr.add hs).allowed).move, add_comm]

/-- No additivity of the charge on arbitrary profiles is used here. -/
theorem parabolic_move (hr : IsParabola r) (hf : Allowed f) :
    conjugate (S.flow r 1) (S.net.cut f) = S.net.cut (f+r) := by
  apply le_antisymm
  · apply conjugate_le.mpr
    refine S.net.cut_le (fun s hs hfs => conjugate_le.mp ?_)
    rw [S.parabolic_pair hr hs]
    exact S.net.cut_anti (fun y => add_le_add_left (hfs y) _)
  · apply S.net.generate _ _ (isOpen_region _)
    intro p hp
    obtain ⟨s, hs, hfs, hps⟩ := exists_parabola_add hf hr hp
    refine ⟨_, isOpen_region _, hps, ?_⟩
    change S.net.cut (s+r) ≤ _
    rw [← S.parabolic_pair hr hs]
    exact conjugate_mono _ (S.net.cut_anti hfs)

theorem parabolic_commute (hr : IsParabola r) (hf : Allowed f) (u v : ℝ) :
    Commute (S.flow r u) (S.flow f v) :=
  (S.path hr.allowed).commute (S.path hf) (S.path (hf.add hr.allowed))
    (S.parabolic_move hr hf) _ _

theorem move_parabola (hf : Allowed f) (hr : IsParabola r) :
    conjugate (S.flow f 1) (S.net.cut r) = S.net.cut (f+r) := by
  rw [← (S.path hr.allowed).move, ← conjugate_mul,
    ← (S.parabolic_commute hr hf 1 1).eq, conjugate_mul, (S.path hf).move,
    S.parabolic_move hr hf]

/-- Translating a general cut by another profile has a fixed direction
of inclusion. This step alone does not assert equality. -/
theorem move_le (hf : Allowed f) (g : Profile) :
    conjugate (S.flow f 1) (S.net.cut g) ≤ S.net.cut (f+g) := by
  apply conjugate_le.mpr
  refine S.net.cut_le (fun r hr hgr => conjugate_le.mp ?_)
  rw [S.move_parabola hf hr]
  exact S.net.cut_anti (fun y => add_le_add_right (hgr y) _)

end System
end UniqueCFT.Geometry.Wedge
end
