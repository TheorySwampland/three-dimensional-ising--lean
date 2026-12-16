module

public import UniqueCFT.Entropy.Loop.Corner.PivotMotion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The graphs with fixed endpoints satisfy the geometric bounds
for the finite sweep. The rays recede outside the two endpoints. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Corner

open Real Set

variable {s T α β x : ℝ}

theorem antitoneOn_pivotHeight (hs : 0 ≤ s) (ht : s < T) (hx : T ≤ |x|) :
    AntitoneOn (fun b => pivotHeight s T b x) (Icc 0 (π/2)) := by
  intro a ha b hb hab
  change pivotHeight s T b x ≤ pivotHeight s T a x
  rw [pivotHeight_tail hs ha (ht.le.trans hx),pivotHeight_tail hs hb (ht.le.trans hx)]
  exact mul_le_mul_of_nonpos_right (pivot_tan_mono ha hb hab) (sub_nonpos.mpr hx)

theorem pivotHeight_le_ray (hs : 0 ≤ s) (hb : β ∈ Icc 0 (π/2)) (x : ℝ) :
    pivotHeight s T β x ≤ tan (β/2) * Pivot.room T x := by
  have hc := pivot_cos_pos hb
  rcases le_total (s*sin (β/2)) |x| with hx | hx
  · exact (pivotHeight_ray hs hc hx).le
  have h : cos (β/2)*√(s^2-x^2) + sin (β/2)*|x| ≤ s := by
    apply (le_abs_self _).trans
    rw [← sq_le_sq₀ (abs_nonneg _) hs,sq_abs]
    calc
      _ = ((√(s^2-x^2))^2 + |x|^2) * (sin (β/2)^2 + cos (β/2)^2) -
          (sin (β/2)*√(s^2-x^2) - cos (β/2)*|x|)^2 := by ring
      _ ≤ s^2 := by
        rw [sq_sqrt (profile_radicand hs hx),sq_abs,sin_sq_add_cos_sq,sub_add_cancel,mul_one]
        exact sub_le_self _ (sq_nonneg _)
  rw [pivotHeight,profile_arc hx,tan_eq_sin_div_cos,Pivot.room]
  field_simp
  linarith only [h]

theorem pivotHeight_nonneg (hs : 0 ≤ s) (ht : s < T) (hb : β ∈ Icc 0 (π/2)) (hx : |x| < T) :
    0 ≤ pivotHeight s T β x := by
  rw [← pivotHeight_zero hs T x]
  exact (strictMonoOn_pivotHeight hs ht hx).monotoneOn
    (left_mem_Icc.mpr pi_div_two_pos.le) hb hb.1

theorem pivot_fits (hs : 0 ≤ s) (ht : s < T) (ha : α ∈ Icc 0 (π/2)) (hb : β ∈ Icc 0 (π/2)) :
    Pivot.Fits T (pivotHeight s T α) (pivotHeight s T β) where
  inside x hx := by
    have hx' := sub_pos.mp (show 0 < T - |x| from hx)
    refine ⟨pivotHeight_nonneg hs ht ha hx',pivotHeight_nonneg hs ht hb hx',
      (pivotHeight_le_ray hs hb x).trans ?_⟩
    exact mul_le_mul_of_nonneg_right ((pivot_tan_range hb).2.trans one_le_two) hx.le
  outside x hx := by
    have hx' := sub_nonpos.mp (show T - |x| ≤ 0 from hx)
    rw [pivotHeight_tail hs hb (ht.le.trans hx')]
    exact ⟨le_mul_of_le_one_left hx (pivot_tan_range hb).2,
      mul_nonpos_of_nonneg_of_nonpos (pivot_tan_range hb).1 hx⟩

end UniqueCFT.Entropy.Sweep.Shoulder.Corner
end
