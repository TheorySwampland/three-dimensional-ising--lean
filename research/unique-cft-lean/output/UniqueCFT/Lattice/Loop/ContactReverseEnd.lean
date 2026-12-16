module

public import UniqueCFT.Lattice.Loop.ContactReverseCollar
import Mathlib.Tactic.Linarith

/-! The retained portion of each wing lies in a true arm of a small
disk contact. The transversely cut portion still lies in the same
arm after widening by twice the separation distance. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop.Reverse

open Set Metric Curve

variable {m L ρ r : ℝ} {o i b : Bool} {z w : ℂ}

def innerSide (m L ρ r : ℝ) (o b : Bool) (z : ℂ) : Prop :=
  side m z ^ 2 + high m L ρ o b z ^ 2 ≤ radius L ρ b ^ 2 ∧
    radius L ρ b - r - δ r < high m L ρ o b z

theorem norm_side (m L ρ r : ℝ) (o b : Bool) (z : ℂ) :
    |side m z| ≤ ‖localFrame m L ρ r o b z‖ := by
  have hs := Complex.abs_re_le_norm (outerFrame m (level L ρ b) r (face o b) z)
  rwa [(outerFrame_coord _ _ _ _ _).1,abs_orient] at hs

theorem coord_abs (h : 0 < orient i (side m z)) : |side m z| = orient i (side m z) :=
  (abs_orient i _).symm.trans (abs_of_pos h)

theorem piece_gap (hz : z ∈ piece m L ρ r o b false) {b' : Bool}
    (hw : z ∈ piece m L ρ r o b' true) : False :=
  hz.1.not_ge (neg_pos.mp hw.1).le

theorem joint_or_rim (hz : ‖localFrame m L ρ r o b z‖ ≤ r) :
    z ∈ joint m L ρ r o ∪ rim m L ρ r o := by
  rcases hz.eq_or_lt with hh|hh
  · exact Or.inr (mem_rim hh)
  exact Or.inl (base_joint (mem_base.mpr hh))

namespace Size
variable (s : Size L ρ r)
include s

theorem close_side (hz : z ∈ outside m L ρ o \ hole m L ρ r o)
    (hj : z ∉ joint m L ρ r o) (hx : |side m z| ≤ 3*r/2) :
    ∃ b, innerSide m L ρ r o b z := by
  have hc : z ∈ collar m L ρ r o := by
    by_contra hn
    exact hz.2 ⟨hz.1,fun he => hn (he.resolve_right hj)⟩
  exact s.near_outside hz.1 hc hx

theorem side_upper (hz : innerSide m L ρ r o b z) : high m L ρ o b z ≤ radius L ρ b := by
  have hp : 0 ≤ radius L ρ b := by linarith only [s.lower b,s.pos]
  have h : high m L ρ o b z ^ 2 ≤ radius L ρ b ^ 2 :=
    (le_add_of_nonneg_left (sq_nonneg _)).trans hz.1
  exact (le_abs_self _).trans ((sq_le_sq₀ (abs_nonneg _) hp).mp (by rwa [sq_abs]))

theorem side_lt (hz : innerSide m L ρ r o b z) (hx : 0 < |side m z|) :
    high m L ρ o b z < radius L ρ b := by
  refine lt_of_le_of_ne (s.side_upper hz) ?_
  intro he
  have hh := hz.1
  rw [he] at hh
  have hs := sq_pos_of_pos hx
  rw [sq_abs] at hs
  linarith only [hs,hh]

theorem axis (hz : z ∈ outside m L ρ o \ hole m L ρ r o) (hx : side m z = 0) :
    z ∈ joint m L ρ r o ∪ rim m L ρ r o := by
  by_cases hj : z ∈ joint m L ρ r o
  · exact Or.inl hj
  obtain ⟨b,hb⟩ := s.close_side hz hj (by rw [hx,abs_zero]; linarith only [s.rad])
  refine joint_or_rim (b := b) ?_
  rw [← sq_le_sq₀ (norm_nonneg _) s.rad.le,frame_sq,hx,zero_pow (by decide : 2 ≠ 0),
    zero_add,← sq_abs, sq_le_sq₀ (abs_nonneg _) s.rad.le]
  exact abs_le.mpr (by constructor <;> linarith only [hb.2,s.side_upper hb,s.tiny,s.rad])

theorem retained (hz : z ∈ outside m L ρ o \ hole m L ρ r o)
    (hj : z ∉ joint m L ρ r o) (hp : 0 < orient i (side m z))
    (hx : orient i (side m z) ≤ 3*r/2) :
    (∃ b, z ∈ piece m L ρ r o b i) ∨ z ∈ rim m L ρ r o := by
  obtain ⟨b,hb⟩ := s.close_side hz hj (by rwa [coord_abs hp])
  rcases lt_or_ge r ‖localFrame m L ρ r o b z‖ with hu|hu
  · refine Or.inl ⟨b,hp,by linarith only [hx,s.rad],?_,hu⟩
    have hh := s.side_lt hb (by rwa [coord_abs hp])
    exact abs_lt.mpr (by constructor <;> linarith only [hb.2,hh,s.tiny,s.rad])
  exact Or.inr ((joint_or_rim hu).resolve_left hj)

theorem widened (hz : z ∈ outside m L ρ o \ hole m L ρ r o)
    (hj : z ∉ joint m L ρ r o) (hp : 5*r/4 ≤ orient i (side m z))
    (hx : orient i (side m z) ≤ 3*r/2) (hd : dist w z < 2*δ r) :
    ∃ b, w ∈ piece m L ρ r o b i := by
  have h₀ : 0 < orient i (side m z) := by linarith only [hp,s.rad]
  obtain ⟨b,hb⟩ := s.close_side hz hj (by rwa [coord_abs h₀])
  have ha : r ≤ |side m z| := by rw [coord_abs h₀]; linarith only [hp,s.rad]
  have hu : high m L ρ o b z + 2*δ r < radius L ρ b :=
    away_apex_two s.rad (s.lower' b) (s.upper b) ha hb.1
  have h₁ : |orient i (side m w)-orient i (side m z)| < 2*δ r := by
    rw [orient_dist]
    exact (side_dist m w z).trans_lt hd
  have h₂ := abs_lt.mp ((high_dist m L ρ o b w z).trans_lt hd)
  have h₃ : r < orient i (side m w) := by linarith only [(abs_lt.mp h₁).1,hp,s.tiny,s.rad]
  refine ⟨b,s.rad.trans h₃,?_,?_,?_⟩
  · linarith only [(abs_lt.mp h₁).2,hx,s.tiny,s.rad]
  · exact abs_lt.mpr (by constructor <;> linarith only [h₂.1,h₂.2,hb.2,hu,s.rad,s.tiny])
  exact h₃.trans_le ((le_abs_self _).trans (by rw [abs_orient]; exact norm_side _ _ _ _ _ _ _))

end Size
end UniqueCFT.Entropy.Sweep.ArcLoop.Reverse
end
