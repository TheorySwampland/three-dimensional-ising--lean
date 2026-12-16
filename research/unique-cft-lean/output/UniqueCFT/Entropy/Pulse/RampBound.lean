module

public import UniqueCFT.Entropy.Pulse.Ramp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The terminal level agrees with the original profile up to half a
layer away from two shoulders. The profile outside the enlarged marked
interval is unchanged at every stage. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.Layer.Ramp.Data

open Set

variable {L u v c M β x : ℝ} {f : ℝ → ℝ} {n : ℕ} (d : Data L u v c M f)

include d

theorem outside (hβ : 0 < β) (n : ℕ) (hx : x ≤ u-β ∨ v+β ≤ x) :
    level u v c M β f n x = f x := by
  have hs : score u v M β x ≤ -M := by
    have he : min (x-u) (v-x) ≤ -β := hx.elim
      (fun h => (min_le_left _ _).trans (by linarith only [h]))
      (fun h => (min_le_right _ _).trans (by linarith only [h]))
    exact (mul_le_mul_of_nonneg_left he (div_nonneg d.pos.le hβ.le)).trans_eq (by
      rw [mul_neg,div_mul_cancel₀ _ hβ.ne'])
  have ht : target u v c M β f x ≤ 0 :=
    (min_le_right _ _).trans (by linarith only [hs,d.pos])
  have hm := (d.upper x).trans (add_le_add_right
    ((show M ≤ 0 - score u v M β x by linarith only [hs]).trans (le_max_right 0 _)) c)
  rw [level, stack_zero hβ n ht, add_zero, base, min_eq_left hm]

theorem above_floor (hβ : 0 < β) (n : ℕ) (x : ℝ) :
    c ≤ level u v c M β f n x := by
  induction n with
  | zero =>
    rw [level_zero, base]
    exact le_min (d.lower x) (le_add_of_nonneg_right (le_max_left _ _))
  | succ n ih => exact ih.trans ((d.raise hβ n).mono x)

theorem below (hβ : 0 < β) (n : ℕ) (x : ℝ) :
    level u v c M β f n x ≤ f x + β/2 := by
  rcases le_total (target u v c M β f x) 0 with ht | ht
  · rw [level, stack_zero hβ n ht, add_zero]
    exact (min_le_left _ _).trans (le_add_of_nonneg_right (half_pos hβ).le)
  have hs : 0 ≤ score u v M β x :=
    d.pos.le.trans (sub_nonneg.mp (ht.trans (min_le_right _ _)))
  rw [level,d.flat hs]
  linarith only [(stack_bounds hβ n ht).2,
    (show target u v c M β f x ≤ f x-c from min_le_left _ _)]

theorem inside_final (hβ : 0 < β) (hn : M ≤ n*β)
    (hx : x ∈ Icc (u+2*β) (v-2*β)) :
    f x ≤ level u v c M β f n x := by
  have hs : 2*M ≤ score u v M β x := by
    have he : 2*β ≤ min (x-u) (v-x) :=
      le_min (by linarith only [hx.1]) (by linarith only [hx.2])
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left he (div_nonneg d.pos.le hβ.le))
    rw [mul_left_comm,div_mul_cancel₀ _ hβ.ne']
  have ht : target u v c M β f x = f x-c :=
    min_eq_left (by linarith only [hs,d.upper x])
  rw [level,d.flat (by linarith only [hs,d.pos]),ht]
  have hl := (stack_bounds hβ n (sub_nonneg.mpr (d.lower x))).1
  rw [min_eq_right (by linarith only [hn,d.upper x])] at hl
  linarith only [hl]

theorem support (hβ : 0 < β) (hl : β ≤ u) (hr : β ≤ L-v) (n : ℕ)
    (hx : x ∉ Icc 0 L) : level u v c M β f n x = f x := by
  apply d.outside hβ
  by_contra! h
  exact hx ⟨by linarith only [h.1,hl],by linarith only [h.2,hr]⟩

theorem interior_error (hβ : 0 < β) (hn : M ≤ n*β)
    (hl : x ∉ Icc (u-β) (u+2*β)) (hr : x ∉ Icc (v-2*β) (v+β)) :
    |f x - level u v c M β f n x| ≤ β/2 := by
  refine abs_le.mpr ⟨by linarith only [d.below hβ n x], ?_⟩
  by_cases he : x ≤ u-β ∨ v+β ≤ x
  · rw [d.outside hβ n he, sub_self]
    exact (half_pos hβ).le
  push Not at he
  have hx : x ∈ Icc (u+2*β) (v-2*β) :=
    ⟨le_of_not_ge fun h => hl ⟨he.1.le,h⟩, le_of_not_ge fun h => hr ⟨h,he.2.le⟩⟩
  exact (sub_nonpos.mpr (d.inside_final hβ hn hx)).trans (half_pos hβ).le

theorem global_error (hβ : 0 < β) (n : ℕ) (x : ℝ) :
    |f x - level u v c M β f n x| ≤ β/2 + M := by
  exact abs_le.mpr ⟨by linarith only [d.below hβ n x,d.pos],
    by linarith only [d.above_floor hβ n x,d.upper x,hβ]⟩

end UniqueCFT.Geometry.Pulse.Layer.Ramp.Data
end
