module

public import UniqueCFT.Geometry.Pulse.Short.Track
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Simultaneous nonnegative changes of the two guarded exterior
wedges. A single previous change is a valid larger reference at every
subsequent stage. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.Short

open Set

variable {a L : ℝ}

structure Shift (L : ℝ) where
  val : ℝ → ℝ
  nonneg : ∀ x, 0 ≤ val x
  lip : ∃ C : ℝ, ∀ x y, |val x - val y| ≤ C * |x-y|
  near : ∃ δ : ℝ, 0 < δ ∧ ∀ x, depth L x ≤ δ → val x = 0

namespace Shift

variable (f : Shift L)

@[fun_prop] theorem continuous : Continuous f.val := by
  obtain ⟨C,hC⟩ := f.lip
  refine (LipschitzWith.of_dist_le_mul (K := ⟨max C 0,le_max_right _ _⟩) ?_).continuous
  intro x y
  rw [Real.dist_eq,Real.dist_eq]
  exact (hC x y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))

theorem out (x : ℝ) (hx : x ∉ Ioo 0 L) : f.val x = 0 := by
  obtain ⟨δ,hd,he⟩ := f.near
  apply he
  rcases not_and_or.mp hx with h | h
  · exact min_le_of_left_le ((le_of_not_gt h).trans hd.le)
  · exact min_le_of_right_le (by linarith only [h,hd])

theorem support : tsupport f.val ⊆ Icc 0 L := by
  refine closure_minimal (fun x hx => ?_) isClosed_Icc
  exact Ioo_subset_Icc_self (by_contra fun h => hx (f.out _ h))

theorem compact : HasCompactSupport f.val :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) f.support

end Shift

structure Drop (L : ℝ) where
  top : Shift L
  bottom : Shift L

namespace Drop

variable (d : Drop L) (i : Rails.GuardedPair a L)

def rails : Rails a L where
  g x := i.val.g x - d.top.val x
  k x := i.val.k x + d.bottom.val x
  pos := i.val.pos
  length := i.val.length
  g_cont := i.val.g_cont.sub d.top.continuous
  k_cont := i.val.k_cont.add d.bottom.continuous
  g_out x hx := by rw [i.val.g_out x hx,d.top.out x hx,sub_zero]
  k_out x hx := by rw [i.val.k_out x hx,d.bottom.out x hx,add_zero]
  gap := by
    obtain ⟨δ,hδ,h⟩ := i.val.gap
    exact ⟨δ,hδ,fun x y => by linarith only [h x y,d.top.nonneg x,d.bottom.nonneg y]⟩

theorem guarded : (d.rails i).Guarded := by
  obtain ⟨A,hA⟩ := i.property.upper
  obtain ⟨B,hB⟩ := i.property.lower
  obtain ⟨C,hC⟩ := d.top.lip
  obtain ⟨D,hD⟩ := d.bottom.lip
  obtain ⟨u,hu,h₁⟩ := i.property.near
  obtain ⟨v,hv,h₂⟩ := d.top.near
  obtain ⟨w,hw,h₃⟩ := d.bottom.near
  refine ⟨⟨A+C,fun x y => ?_⟩, ⟨B+D,fun x y => ?_⟩,
    min u (min v w),lt_min hu (lt_min hv hw),fun x hx => ?_⟩
  · simp only [rails]
    rw [sub_sub_sub_comm,add_mul]
    exact (abs_sub _ _).trans (add_le_add (hA x y) (hC x y))
  · simp only [rails]
    rw [add_sub_add_comm,add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hB x y) (hD x y))
  · have he : depth L x ≤ min u (min v w) := by
      rcases hx with h | h
      · exact min_le_of_left_le h
      · exact min_le_of_right_le (by linarith only [h])
    obtain ⟨ha,hb,hc⟩ := le_min_iff.mp he |>.imp_right le_min_iff.mp
    obtain ⟨h₄,h₅⟩ := h₁ x ((min_le_iff.mp ha).imp_right fun h => by linarith only [h])
    simp only [rails,h₄,h₅,h₂ x hb,h₃ x hc,sub_self,add_zero,and_self]

def move : Rails.GuardedPair a L := ⟨d.rails i,d.guarded i⟩

theorem le : d.move i ≤ i :=
  ⟨fun x => sub_le_self _ (d.top.nonneg x),fun x => le_add_of_nonneg_right (d.bottom.nonneg x)⟩

theorem mono {i j : Rails.GuardedPair a L} (h : i ≤ j) : d.move i ≤ d.move j :=
  ⟨fun x => sub_le_sub (h.1 x) le_rfl, fun x => add_le_add_left (h.2 x) _⟩

theorem upper_diff : i.val.g - (d.move i).val.g = d.top.val :=
  funext fun _ => sub_sub_cancel _ _

theorem lower_diff : (d.move i).val.k - i.val.k = d.bottom.val :=
  funext fun _ => add_sub_cancel_left _ _

theorem swapped_diff : i.val.swap.g - (d.move i).val.swap.g = d.bottom.val := by
  funext x
  simp [Rails.swap_g,Layer.lower,move,rails]

theorem lower_growth (x : ℝ) : (d.move i).val.k x = i.val.k x + d.bottom.val x := rfl
theorem upper_growth (x : ℝ) : (d.move i).val.g x = i.val.g x - d.top.val x := rfl

/-- A sequence of full changes, stopped before index n. -/
def run (f : ℕ → Drop L) : ℕ → Rails.GuardedPair a L
  | 0 => i
  | n+1 => (f n).move (run f n)

variable (f : ℕ → Drop L)

theorem run_anti : Antitone (run i f) :=
  antitone_nat_of_succ_le fun k => (f k).le _

theorem run_le (n : ℕ) : run i f n ≤ i := (run_anti i f (Nat.zero_le n) : _ ≤ run i f 0)

theorem run_step {j n : ℕ} (h : j < n) : run i f n ≤ (f j).move i :=
  (run_anti i f h).trans ((f j).mono (run_le i f j))

end Drop
end UniqueCFT.Geometry.Pulse.Short
end
