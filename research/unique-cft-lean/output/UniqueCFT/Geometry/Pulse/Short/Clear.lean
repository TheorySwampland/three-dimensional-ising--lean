module

public import UniqueCFT.Geometry.Pulse.Short.Track
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Clearance in path coordinates implies a platform estimate at the
corresponding physical point. Only the latest smaller reference needs
to be controlled, independently of all subsequent changes. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.Short.Tracks

open Set

variable {a L ε m ρ s x D : ℝ} {i j : Rails a L} (t : Tracks i ε m)

private theorem taylor_scale (ha : 0 < a) (he : 0 < ε) (hp : 0 < ρ)
    (hs : ρ ≤ s) (hn : ρ^2 ≤ a*ε*s) (d : ℝ) :
    2/(a*ε)*d^2 + |d| + s/ρ*|d| ≤ 4*s*(|d|/ρ+(d/ρ)^2) := by
  have hc : 2/(a*ε) ≤ 2*s/ρ^2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hn]
  have h₁ : |d| ≤ s*(|d|/ρ) := by
    rw [← mul_div_assoc,le_div_iff₀ hp,mul_comm s]
    exact mul_le_mul_of_nonneg_left hs (abs_nonneg _)
  have h₂ := mul_le_mul_of_nonneg_right hc (sq_nonneg d)
  rw [div_mul_eq_mul_div (2*s),mul_div_assoc,← div_pow] at h₂
  rw [div_mul_eq_mul_div s,mul_div_assoc s]
  have h₃ := mul_nonneg (hp.trans_le hs).le (sq_nonneg (d/ρ))
  linarith only [h₁,h₂,h₃,abs_nonneg d]

/-- The reference is allowed to include a downward shift with a
scale-controlled Lipschitz constant. -/
theorem room (hp : 0 < ρ) (hs : ρ ≤ s) (hn : ρ^2 ≤ a*ε*s)
    (hx : ρ ≤ depth L x)
    (hl : ∀ y z, |(i.g y-j.g y)-(i.g z-j.g z)| ≤ s/ρ*|y-z|)
    (hg : ∀ p q, |p-t.top.coord.symm x| ≤ ρ/ε →
      s/128 ≤ j.k (t.bottom.coord q) - j.g (t.top.coord p) +
        (t.top.coord p-t.bottom.coord q)^2/a) :
    Room j 128 ρ s x := by
  have ht := t.top.fraction
  have hu := t.top.slow
  have ha := i.pos
  have hb := hp.trans_le hs
  have h₀ : ρ^2 ≤ a*s := hn.trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hb.le hu) ha.le)
  have h₁ (y : ℝ) (he : |y-x| ≤ ρ/128) (u : ℝ) :
      s/128 ≤ j.k u - j.g y + (y-u)^2/a := by
    have h₂ : |t.top.coord.symm y - t.top.coord.symm x| ≤ ρ/ε :=
      (t.top.inverse y x).trans (div_le_div_of_nonneg_right (by linarith only [he,hp]) ht.le)
    simpa only [OrderIso.apply_symm_apply] using hg _ (t.bottom.coord.symm u) h₂
  have hh := le_depth.mp hx
  have h₂ : x ≤ L-ρ := by linarith only [hh.2]
  refine ⟨by norm_num,hp,hb,h₀,?_,h₁,cap_of_gap hp hh.1 h₂ h₁⟩
  obtain ⟨B,hB⟩ := t.top.tangent x
  refine ⟨B,frame_of_tangent hp hs hh.1 h₂ (fun y => ?_) (fun y hy => ?_)⟩
  · refine le_trans ?_ (taylor_scale ha ht hp hs hn (y-x))
    obtain ⟨h₃,h₄⟩ := abs_le.mp (hl y x)
    obtain ⟨h₅,h₆⟩ := abs_le.mp (hB y)
    exact abs_le.mpr ⟨by linarith only [h₄,h₅], by linarith only [h₃,h₆]⟩
  · refine le_trans ?_ (taylor_scale ha ht hp hs hn (y-x))
    have he := hl y x
    rw [i.g_out y hy,j.g_out y hy,sub_self,zero_sub,abs_neg] at he
    obtain ⟨h₃,h₄⟩ := abs_le.mp he
    obtain ⟨h₅,h₆⟩ := abs_le.mp (t.top.remote x y hy)
    exact abs_le.mpr ⟨by linarith only [h₄,h₅], by linarith only [h₃,h₆]⟩

include t in
theorem first_room (hp : 0 < ρ) (hs : ρ ≤ a) (hn : ρ^2 ≤ a*ε*a)
    (hx : ρ ≤ depth L x) : Room i 128 ρ a x := by
  apply t.room hp hs hn hx
  · intro y z
    simp only [sub_self,abs_zero]
    exact mul_nonneg (div_nonneg i.pos.le hp.le) (abs_nonneg _)
  intro p q _
  linarith only [t.gap p q,i.pos,
    div_nonneg (mul_nonneg t.top.fraction.le (sq_nonneg (p-q))) i.pos.le]

/-- At a later scale a single preceding quarter-height payment suffices.
Far partners are covered by the original quadratic margin. -/
theorem next_room (hp : 0 < ρ) (hs : ρ ≤ s) (hn : ρ^2 = a*ε*s)
    (hd : ρ = ε*D) (ha : a ≤ s) (hx : 8*D ≤ depth L (t.top.coord.symm x))
    (hji : j ≤ i)
    (hl : ∀ y z, |(i.g y-j.g y)-(i.g z-j.g z)| ≤ s/ρ*|y-z|)
    (hc : ∀ p q, 7*D ≤ depth L p → |p-q| ≤ D →
      s/4 ≤ (i.g (t.top.coord p)-j.g (t.top.coord p)) +
        (j.k (t.bottom.coord q)-i.k (t.bottom.coord q))) :
    Room j 128 ρ s x := by
  have he := t.top.fraction
  have hD : 0 < D := pos_of_mul_pos_right (hd ▸ hp : 0 < ε*D) he.le
  have h₀ : ρ ≤ depth L x := by
    have hh := t.top.depth_lower (le_trans (by positivity) hx)
    rw [OrderIso.apply_symm_apply] at hh
    rw [hd]
    exact le_trans (mul_le_mul_of_nonneg_left (by linarith only [hx,hD]) he.le) hh
  apply t.room hp hs hn.le h₀ hl
  intro p q hu
  rw [hd,mul_div_cancel_left₀ _ he.ne'] at hu
  have hh : 7*D ≤ depth L p := by
    have hm := depth_sub L (t.top.coord.symm x) p
    rw [abs_sub_comm] at hm
    linarith only [hm,hu,hx]
  have hi := t.gap p q
  rcases le_total |p-q| D with h | h
  · linarith only [hc p q hh h,hi,i.pos,hp,hs,
      div_nonneg (mul_nonneg he.le (sq_nonneg (p-q))) i.pos.le]
  · have hh' : s ≤ ε*(p-q)^2/a := by
      have hd' : ε*D^2 = a*s := by
        rw [hd] at hn
        apply mul_left_cancel₀ he.ne'
        linarith only [hn]
      have hm := pow_le_pow_left₀ hD.le h 2
      rw [sq_abs] at hm
      rw [le_div_iff₀' i.pos,← hd']
      exact mul_le_mul_of_nonneg_left hm he.le
    linarith only [hi,hh',ha,i.pos,hji.1 (t.top.coord p),hji.2 (t.bottom.coord q)]

end UniqueCFT.Geometry.Pulse.Short.Tracks
end
