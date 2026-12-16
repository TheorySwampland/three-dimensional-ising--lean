module

public import UniqueCFT.Geometry.Pulse.LayerNarrow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A central edit on a flat section. The new profile equals the
target throughout the central interval after leaving two arbitrarily
thin shoulders. A vacuous edit needs no relation step. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.Layer

open Set

variable {L β W P a b t d c : ℝ} {f g : ℝ → ℝ}

private theorem scale_lip (c : ℝ) (h : Lip f) : Lip (fun x => c * f x) := by
  obtain ⟨M,hM⟩ := h
  refine ⟨|c| * M,fun x y => ?_⟩
  rw [← mul_sub,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hM x y) (abs_nonneg _)

/-- Width `64*t` leaves the requested padding on both sides.
The central edit itself has half-width at most `t`. -/
theorem peak (hβ : 0 < β) (hP : 4 ≤ P) (ht : 0 < t) (hd : 0 < d) (hw : 64*t ≤ W)
    (hx : P*(64*t) ≤ (b-a)/2) (hf : Lip f) (hg : Lip g)
    (hm : f ≤ g) (hb : ∀ x, g x ≤ f x + β)
    (hs : Icc a b ⊆ Ioo 0 L ∩ {x | f x = c}) :
    let y := (a+b)/2
    ∃ u, Lip u ∧ f ≤ u ∧ u ≤ g ∧ (∀ x, x ∉ Ioo (y-t) (y+t) → u x = f x) ∧
      (∀ x ∈ Icc (y-t+d) (y+t-d), u x = g x) ∧
      Relation.ReflTransGen (fun f' g' => Narrow L β W P f' g' ∧ Lip g' ∧ g' ≤ g) f u := by
  let y := (a+b)/2
  let tent := fun x => max 0 (min (x-(y-t)) (y+t-x))
  have hl : Lip tent := (Lip.const 0).max
    ((Lip.identity.sub (Lip.const _)).min ((Lip.const _).sub Lip.identity))
  let u := fun x => min (g x) (f x + β/d * tent x)
  have hu : Lip u := hg.min (hf.add (scale_lip _ hl))
  have hfu : f ≤ u := fun x => le_min (hm x) <| le_add_of_nonneg_right <|
    mul_nonneg (div_nonneg hβ.le hd.le) (le_max_left _ _)
  have hug : u ≤ g := fun _ => min_le_left _ _
  have he (x : ℝ) (h : x ∉ Ioo (y-t) (y+t)) : u x = f x := by
    have hn : min (x-(y-t)) (y+t-x) ≤ 0 := by
      by_contra! hn
      exact h ⟨sub_pos.mp (lt_min_iff.mp hn).1,sub_pos.mp (lt_min_iff.mp hn).2⟩
    change min (g x) (f x + β/d * max 0 _) = f x
    rw [max_eq_left hn,mul_zero,add_zero,min_eq_right (hm x)]
  refine ⟨u,hu,hfu,hug,he,?_,?_⟩
  · intro x h
    change x ∈ Icc (y-t+d) (y+t-d) at h
    have ht' : d ≤ tent x := le_max_of_le_right <| le_min
      (by linarith only [h.1]) (by linarith only [h.2])
    refine min_eq_left ((hb x).trans (add_le_add_right ?_ _))
    exact (div_mul_cancel₀ β hd.ne').symm.le.trans
      (mul_le_mul_of_nonneg_left ht' (div_nonneg hβ.le hd.le))
  by_cases h : ∃ x, u x ≠ f x
  · have hs' : closure {x | u x ≠ f x} ⊆ Icc (y-t) (y+t) :=
      closure_minimal (fun x hx => Ioo_subset_Icc_self (by_contra fun hp => hx (he x hp)))
        isClosed_Icc
    have hr : Icc (y-t) (y+t) ⊆ Ioo a b := by
      intro x h
      have hp := mul_le_mul_of_nonneg_right hP ht.le
      dsimp only [y] at h
      exact ⟨by linarith only [hx,h.1,hp,ht],by linarith only [hx,h.2,hp,ht]⟩
    have hstep : Single L β f u :=
      ⟨hfu,fun x => (hug x).trans (hb x),h,c,a,b,hs'.trans hr,hs⟩
    refine .tail .refl ⟨⟨hstep,y,c,64*t,by positivity,hw,?_,?_⟩,hu,hug⟩
    · intro x hx'
      obtain ⟨h₁,h₂⟩ := abs_le.mp hx'
      unfold y at h₁ h₂
      exact hs ⟨by linarith only [hx,h₁],by linarith only [hx,h₂]⟩
    intro x hne
    have hr' := hs' (subset_closure (show x ∈ {x | u x ≠ f x} from hne))
    exact abs_le.mpr ⟨by linarith only [hr'.1],by linarith only [hr'.2]⟩
  push Not at h
  rw [funext h]

end UniqueCFT.Geometry.Pulse.Layer
end
