module

public import UniqueCFT.Geometry.Pulse.Short.Stages
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Ordered reference pairs for the two phases of a payment. The
reference at level j is valid for the corresponding change in either
phase, including the first level where it is the original pair. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.Short.Tracks

variable {a L m M x : ℝ} {n : ℕ} {i : Rails.GuardedPair a L} {f g h : ℝ → ℝ}
    (t : Tracks i.val (fraction n) m) (hf : UnitSlope f)

def early (j : ℕ) : Drop L := t.primary (gauge i.val.pos n j) hf

def base : ℕ → Rails.GuardedPair a L
  | 0 => i
  | j+1 => (t.early hf j).move i

theorem base_le (j : ℕ) : t.base hf j ≤ i := by
  cases j with
  | zero => exact le_rfl
  | succ j => exact (t.early hf j).le i

theorem le_base {j k : ℕ} (hk : j ≤ k) : Drop.run i (t.early hf) k ≤ t.base hf j := by
  cases j with
  | zero => exact Drop.run_le _ _ _
  | succ j => exact Drop.run_step _ _ hk

private theorem inside {a L m ε : ℝ} {v : ℝ → ℝ} (e : Track a L ε m v)
    (b : Gauge a ε) (hx : 8*b.reach ≤ depth L (e.coord.symm x)) :
    b.width ≤ depth L x := by
  have he := e.depth_lower ((show 0 ≤ 8*b.reach by have := b.positive; positivity).trans hx)
  rw [OrderIso.apply_symm_apply] at he
  rw [b.ratio]
  exact le_trans (mul_le_mul_of_nonneg_left (by linarith only [hx,b.positive]) e.fraction.le) he

theorem base_upper (j : ℕ) (hx : 8*(gauge i.val.pos n j).reach ≤ depth L (t.top.coord.symm x)) :
    Room (t.base hf j).val 128 (gauge i.val.pos n j).width (gauge i.val.pos n j).height x := by
  cases j with
  | zero =>
    have hu := (gauge i.val.pos n 0).units
    have hv := (gauge i.val.pos n 0).narrow
    have he : (gauge i.val.pos n 0).height = a := by simp [gauge]
    rw [he] at hu hv ⊢
    exact t.first_room (gauge i.val.pos n 0).width_pos hv hu.le (inside t.top _ hx)
  | succ j =>
    rw [gauge_succ] at hx ⊢
    exact t.upper_room _ hf hx

theorem base_lower (j : ℕ) (hx : 8*(gauge i.val.pos n j).reach ≤ depth L (t.bottom.coord.symm x)) :
    Room (t.base hf j).val.swap 128 (gauge i.val.pos n j).width (gauge i.val.pos n j).height x := by
  cases j with
  | zero =>
    have hu := (gauge i.val.pos n 0).units
    have hv := (gauge i.val.pos n 0).narrow
    have he : (gauge i.val.pos n 0).height = a := by simp [gauge]
    rw [he] at hu hv ⊢
    exact t.swap.first_room (gauge i.val.pos n 0).width_pos hv hu.le (inside t.bottom _ hx)
  | succ j =>
    rw [gauge_succ] at hx ⊢
    exact t.lower_room _ hf hx

theorem support_upper (j : ℕ) (hg : UnitSlope g) (hh : UnitSlope h) (hm : 0 ≤ M)
    (hx : x ∈ tsupport (t.pay (gauge i.val.pos n j) hg hh hm).top.val) :
    Room (t.base hf j).val 128 (gauge i.val.pos n j).width (gauge i.val.pos n j).height x :=
  t.base_upper hf j (t.top.band_closed _ hg hm hx)

theorem support_lower (j : ℕ) (hg : UnitSlope g) (hh : UnitSlope h) (hm : 0 ≤ M)
    (hx : x ∈ tsupport (t.pay (gauge i.val.pos n j) hg hh hm).bottom.val) :
    Room (t.base hf j).val.swap 128 (gauge i.val.pos n j).width (gauge i.val.pos n j).height x :=
  t.base_lower hf j (t.bottom.band_closed _ hh hm hx)

end UniqueCFT.Geometry.Pulse.Short.Tracks
end
