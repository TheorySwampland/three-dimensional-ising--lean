module

public import UniqueCFT.Geometry.Pulse.Short.Minorant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Bracketing the central continuous change by compact Lipschitz cuts.
The two orders are used for the two open wedges, independently. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.Short

open Wedge Set

variable {w : ℝ} {f : Profile}

theorem Small.bracket (k : Small w f) {ε : ℝ} (he : 0 < ε) :
    ∃ b c, Inner w b ∧ Inner w c ∧ b ≤ f ∧ f ≤ c ∧ ∀ x, c x-b x ≤ ε := by
  have hw := k.pos
  have ha : 0 < 1+(w/64)^2 := by positivity
  obtain ⟨b,hb,hl,hd⟩ := minorant k.continuous k.subquadratic k.nonneg (div_pos he ha)
  let u := tent 0 (w/8) 1
  let c (x : ℝ) := min (u x) (b x+ε)
  have hu : Roof u := Roof.hat (by positivity) one_pos
  have hle : f ≤ c := by
    intro x
    by_cases hx : f x = 0
    · rw [hx]
      exact le_min (hu.nonneg _) (add_nonneg (hb.nonneg _) he.le)
    apply le_min
    · refine le_trans ?_ (le_max_right _ _)
      rw [sub_zero,one_mul]
      linarith only [k.support x hx,k.height x,hw]
    · have hh := pow_le_pow_left₀ (abs_nonneg x) (k.support _ hx) 2
      rw [sq_abs] at hh
      have hm := (hd x).trans (mul_le_mul_of_nonneg_left
        (add_le_add_right hh 1) (div_pos he ha).le)
      rw [div_mul_cancel₀ _ ha.ne'] at hm
      linarith only [hm]
  have hk : Regular c := by
    obtain ⟨R,hr,hR⟩ := hu.compact
    obtain ⟨K,hK,hb'⟩ := hb.slope
    refine ⟨hu.continuous.min (hb.continuous.add continuous_const),⟨R,hr,?_⟩,
      ⟨max 1 K,zero_le_one.trans (le_max_left _ _),?_⟩⟩
    · intro x hx
      rw [show c x = min (u x) (b x+ε) from rfl,hR x hx]
      exact min_eq_left (add_nonneg (hb.nonneg _) he.le)
    · intro x y
      apply (abs_min_sub_min_le_max _ _ _ _).trans
      rw [add_sub_add_right_eq_sub]
      exact max_le ((tent_slope 0 (w/8) one_pos x y).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)))
        ((hb' x y).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)))
  have ht : Inner w c := by
    refine ⟨hk,hw,k.nonneg.trans hle,fun x => (min_le_left _ _).trans ?_,?_⟩
    · exact max_le (by positivity) (sub_le_self _ (by positivity))
    intro x hx
    by_contra! h
    have hz : u x = 0 := by
      rw [show u x = tent 0 (w/8) 1 x from rfl,tent,sub_zero,one_mul]
      exact max_eq_left (sub_nonpos.mpr h.le)
    exact hx ((le_trans (min_le_left _ _) hz.le).antisymm ((k.nonneg.trans hle) x))
  have hs : Inner w b := by
    refine ⟨regular_roof hb,hw,hb.nonneg,fun x => (hl x).trans
      ((hle x).trans (ht.height x)),fun x hx => ht.support x ?_⟩
    intro hh
    exact hx (((hl x).trans ((hle x).trans hh.le)).antisymm (hb.nonneg x))
  exact ⟨b,c,hs,ht,hl,hle,fun x => sub_le_iff_le_add'.mpr (min_le_right _ _)⟩

private theorem higher {p : Point} {g h : Profile} (hp : p ∈ region g)
    {u : ℝ} (hu : 0 < u) (he : (p.1+u,p.2.1,p.2.2-u) ∈ region g)
    (hh : ∀ x, h x ≤ g x+u/2) : p ∈ region h := by
  have ht := pos_of_mem hp
  refine region_anti (g := cover (p.1+u,p.2.1,p.2.2-u/2)) ?_
    (future_subset _ ?_)
  · intro x
    have hm := le_cover he x
    simp only [cover] at hm ⊢
    linarith only [hh x,hm,hu]
  change 0 < p.1 ∧ p.1 < p.1+u ∧ (p.2.1-p.2.1)^2 < (p.2.2-(p.2.2-u/2))*(p.1+u-p.1)
  rw [sub_self,zero_pow (by decide : 2 ≠ 0)]
  exact ⟨ht,lt_add_of_pos_right _ hu,mul_pos (by linarith only [hu]) (by linarith only [hu])⟩

theorem Small.above (k : Small w f) {p : Point} {g : Profile} (hp : p ∈ region (g+f)) :
    ∃ b, Inner w b ∧ f ≤ b ∧ p ∈ region (g+b) := by
  obtain ⟨u,hu,he⟩ := earlier hp
  obtain ⟨_,b,_,hb,hl,hb',ht⟩ := k.bracket (half_pos hu)
  refine ⟨b,hb,hb',higher hp hu he (fun x => ?_)⟩
  rw [Pi.add_apply,Pi.add_apply]
  linarith only [ht x,hl x,hu]

theorem Small.below (k : Small w f) {p : Point} {g : Profile} (hp : p ∈ opposite (g+f)) :
    ∃ b, Inner w b ∧ b ≤ f ∧ p ∈ opposite (g+b) := by
  change reflect p ∈ region (-(g+f)) at hp
  obtain ⟨u,hu,he⟩ := earlier hp
  obtain ⟨b,_,hb,_,hb',hl,ht⟩ := k.bracket (half_pos hu)
  refine ⟨b,hb,hb',?_⟩
  change reflect p ∈ region (-(g+b))
  apply higher hp hu he
  intro x
  rw [Pi.neg_apply,Pi.neg_apply,Pi.add_apply,Pi.add_apply]
  linarith only [ht x,hl x,hu]

end UniqueCFT.Geometry.Pulse.Short
end
