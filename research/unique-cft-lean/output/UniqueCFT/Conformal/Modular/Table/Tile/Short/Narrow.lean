module

public import UniqueCFT.Conformal.Modular.Table.Tile.Layout
public import UniqueCFT.Entropy.Pulse.Short.Path
public import UniqueCFT.Geometry.Pulse.Short.Narrow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The middle negative run compresses the upper coordinate, and
the two positive end runs compress the lower coordinate. The exact
turns at the shoulders determine both widths. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Table.Tile

open Geometry.Pulse Geometry.Wedge Geometry.Pulse.Short Entropy.Pulse Entropy.Pulse.Short Set

variable {R h τ k δ ε : ℝ} {m : ℕ} {s : Speed R h τ k} {F : Profile}

private theorem long_turn (s : Speed R h τ k) (m : ℕ) :
    pathBend h τ k (long m) (3*(m*h)) = -(mean τ k * (m*h)) := by
  have hx := mul_nonneg (Nat.cast_nonneg m) s.step.le
  have ht := mul_pos s.shoulder s.step
  have run (n : ℕ) (b : Bool) :
      pathBend h τ k (List.replicate n (.pulse b)) (n*h) =
        mean τ (strength k (.pulse b)) * (n*h) :=
    (trajectory_run k n b s.step s.shoulder s.short
      ⟨mul_nonneg (Nat.cast_nonneg _) s.step.le,le_rfl⟩).1.trans
        (bend_end _ _ s.step s.shoulder s.short)
  have he (x : ℝ) (h₀ : m*h ≤ x) :
      pathBend h τ k (first m) x = endBend h τ k (first m) :=
    (after k _ s.step s.shoulder s.short (by
      rw [first,duration_run]
      linarith only [ht,h₀])).1
  have he' := (he (3*(m*h)) (by linarith only [hx])).trans (he _ le_rfl).symm
  have hlen : 3*((m:ℝ)*h) - m*h = (↑(2*m:ℕ):ℝ)*h := by push_cast; ring
  rw [long,pathBend_append,he',tail,pathBend_append,first,duration_run,hlen,duration_run,
    sub_self,pathBend_before _ _ s.step s.shoulder s.short ht.le,run,run]
  simp only [strength, Bool.false_eq_true, ↓reduceIte,mean_neg]
  push_cast
  ring

private theorem strip {a L ε δ x y U D p : ℝ} {g : ℝ → ℝ}
    (e : Track a L ε δ g) (hd : 0 < D) (hw : e.coord y - e.coord x ≤ U)
    (hp : x-4*D ≤ p) (hq : p ≤ y+4*D) :
    e.coord p ∈ Icc (e.coord x-8*D) (e.coord x-8*D+(U+32*D)) := by
  have ha := (e.bounds (show x-4*D ≤ x by linarith only [hd])).2
  have hb := (e.bounds (show y ≤ y+4*D by linarith only [hd])).2
  exact ⟨by linarith only [ha,e.coord.monotone hp],
    by linarith only [hb,hw,e.coord.monotone hq,hd]⟩

theorem slim_long {i : Rails (2*R) (duration h (long m))}
    (d : Packet s (long m) δ F i) (he : ε = 1-R*|k|) (_hk : 0 < k)
    (hc : 1-R*mean τ k ≤ 2*ε) :
    (d.tracks he).Slim (4*ε*duration h (long m)) := by
  let u := (m:ℝ)*h
  let L := duration h (long m)
  let U := 4*ε*L
  let t := d.tracks he
  have hu : 0 ≤ u := mul_nonneg (Nat.cast_nonneg _) s.step.le
  have hε := mul_nonneg t.top.fraction.le hu
  have hb := mul_le_mul_of_nonneg_right hc hu
  have hL : L = 4*u := long_duration _ _
  have h₁ : t.top.coord (3*u) - t.top.coord u ≤ U := by
    change s.top (long m) (3*u) - s.top (long m) u ≤ 4*ε*L
    rw [Speed.top_apply,Speed.top_apply,hL]
    unfold u at hε hb ⊢
    rw [long_turn s, (long_step s le_rfl).1,tilt]
    linarith only [hb,hε]
  have h₂ : t.bottom.coord u - t.bottom.coord 0 ≤ U := by
    rw [t.bottom.start,sub_zero]
    change s.bottom (long m) u ≤ 4*ε*L
    rw [Speed.bottom_apply,hL]
    unfold u at hε hb ⊢
    rw [(long_step s le_rfl).1,tilt]
    linarith only [hb,hε]
  have h₃ : t.bottom.coord L - t.bottom.coord (3*u) ≤ U := by
    rw [show t.bottom.coord L = L from t.bottom.finish]
    change L - s.bottom (long m) (3*u) ≤ 4*ε*L
    rw [Speed.bottom_apply,hL]
    unfold u at hε hb ⊢
    rw [long_turn s]
    linarith only [hb,hε]
  refine ⟨fun p => |p-2*u|-u,?_,?_,?_⟩
  · intro x y
    rw [sub_sub_sub_cancel_right]
    simpa only [sub_sub_sub_cancel_right] using abs_abs_sub_abs_le (x-2*u) (y-2*u)
  · intro D hD
    refine ⟨t.top.coord u-8*D,0,fun p _ _ hp => Or.inl ?_⟩
    have h := abs_le.mp (show |p-2*u| ≤ 4*D+u from sub_le_iff_le_add.mp hp)
    exact strip t.top hD h₁ (by linarith only [h.1]) (by linarith only [h.2])
  · intro D hD
    refine ⟨t.bottom.coord 0-8*D,t.bottom.coord (3*u)-8*D,fun p hp hq h => ?_⟩
    change -(|p-2*u|-u) ≤ 4*D at h
    rcases le_total p (2*u) with h₀ | h₀
    · rw [abs_of_nonpos (sub_nonpos.mpr h₀)] at h
      exact Or.inl (strip t.bottom hD h₂ (by linarith only [hp,hD]) (by linarith only [h]))
    · rw [abs_of_nonneg (sub_nonneg.mpr h₀)] at h
      exact Or.inr (strip t.bottom hD h₃ (by linarith only [h])
        (hq.trans (le_add_of_nonneg_right (by positivity))))

end UniqueCFT.Modular.Table.Tile
end
