module

public import UniqueCFT.Geometry.Sector.Transfer.Both
import Mathlib.Tactic.Linarith

/-! An identity on a bounded tent determines the change on every
sufficiently high constant truncation. The second disk is only a
profile here. Its algebra is never identified with an ordinary union. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Sector.Transfer.Panel

open Cone Set Wedge

variable (p : Panel) {n : ℕ} {H : Profile → ℝ}

theorem clipping (h : p.c + p.t * p.m^2 ≤ (n:ℝ)+1) :
    clip (p.Q - p.change) n ⊔ p.tent = clip p.Q n ∧
    clip (p.Q - p.change) n ⊓ p.tent = p.tent - p.change := by
  have he (y : ℝ) :
      max (clip (p.Q - p.change) n y) (p.tent y) = clip p.Q n y ∧
      min (clip (p.Q - p.change) n y) (p.tent y) = p.tent y - p.change y := by
    have ht := (p.tent_upper y).trans h
    have hq := (p.tent_le_pair.trans p.pair_le_Q) y
    simp only [clip,Pi.sub_apply]
    by_cases hb : p.change y = 0
    · rw [hb,sub_zero,sub_zero,max_eq_left (le_min hq ht),min_eq_right (le_min hq ht)]
      exact ⟨rfl,rfl⟩
    have h₁ : 0 ≤ p.u y := le_of_not_ge fun hg => hb (p.change_left hg)
    have h₂ : p.u y ≤ p.m := le_of_not_ge fun hg => hb (p.change_right hg)
    have he := p.tent_eq_Q h₁ h₂
    rw [he] at ht ⊢
    have hl := sub_le_self (p.Q y) (p.change_nonneg y)
    rw [min_eq_left (hl.trans ht),max_eq_right hl,min_eq_left ht,min_eq_left hl]
    exact ⟨rfl,rfl⟩
  exact ⟨funext fun y => (he y).1,funext fun y => (he y).2⟩

theorem Q_below : p.Q ∈ below p.Q :=
  ⟨p.cont_Q,⟨p.c,p.hc,p.lower (p.tent_le_pair.trans p.pair_le_Q)⟩,le_rfl⟩

theorem change_below : p.Q - p.change ∈ below p.Q :=
  ⟨p.cont_Q.sub p.cont_change,
    ⟨p.c,p.hc,p.lower_change (p.tent_le_pair.trans p.pair_le_Q)⟩,p.change_le _⟩

theorem both_below : p.both ∈ below p.Q := below_inf p.change_below p.other.change_below

/-- Transfer of the gain on just one side. -/
theorem clipped_gain (h : ProfileValue Level.bounded H)
    (h₁ : H (p.Q - p.change) - H p.Q = H (p.tent - p.change) - H p.tent)
    (h₂ : p.c + p.t*p.m^2 ≤ (n:ℝ)+1) :
    H (clip (p.Q - p.change) n) - H (clip p.Q n) = H (p.Q - p.change) - H p.Q := by
  have h₃ := h.split _ _ (clip_mem p.change_below n) p.bounded_tent
  rw [(p.clipping h₂).1,(p.clipping h₂).2] at h₃
  linarith only [h₁,h₃]

/-- Two reflected changes in the same physical frame. The left and
right gains are charged to a single clipped profile. -/
theorem both_gain (h : ProfileValue Level.bounded H)
    (h₁ : H (p.Q - p.change) - H p.Q = H (p.tent - p.change) - H p.tent)
    (h₂ : H (p.Q - p.other.change) - H p.Q =
      H (p.other.tent - p.other.change) - H p.other.tent)
    (h₃ : H p.both + H p.Q = H (p.Q - p.change) + H (p.Q - p.other.change))
    (hn : p.c + p.t*p.m^2 ≤ (n:ℝ)+1) :
    H (clip p.both n) - H (clip p.Q n) = H p.both - H p.Q := by
  have hu : clip (p.Q - p.change) n ⊔ clip (p.Q - p.other.change) n = clip p.Q n := by
    funext y
    exact (min_max_distrib_right _ _ _).symm.trans (congrArg (fun s => min s ((n:ℝ)+1)) (p.stays y))
  have hd : clip (p.Q - p.change) n ⊓ clip (p.Q - p.other.change) n = clip p.both n := by
    funext y
    simp only [clip,both,Pi.inf_apply]
    rw [inf_inf_inf_comm,inf_idem]
  have h₄ := h.split _ _ (clip_mem p.change_below n) (clip_mem p.other.change_below n)
  change H _ + H (clip (p.Q - p.other.change) n) = H (_ ⊔ clip (p.Q - p.other.change) n) +
    H (_ ⊓ clip (p.Q - p.other.change) n) at h₄
  rw [hu,hd] at h₄
  have h₅ := p.other.clipped_gain h h₂ hn
  change H (clip (p.Q - p.other.change) n) - H (clip p.Q n) =
    H (p.Q - p.other.change) - H p.Q at h₅
  linarith only [h₃,h₄,h₅,p.clipped_gain h h₁ hn]

end UniqueCFT.Geometry.Sector.Transfer.Panel
end
