module

public import UniqueCFT.Entropy.Repair.Join.Link
public import UniqueCFT.Entropy.Repair.Trap
import Mathlib.Tactic.Ring

/-! Both orientations of the three internal joins of the actual
repair patch meet the same two-disk estimate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Repair.Join

open Geometry Geometry.FourArc Sweep Sweep.Anchor MeasureTheory

def Aligned (j : Link) := ∀ {a β : ℝ}, Ordered a → β ≤ a → j.Trapped a β

private theorem first_interval {N R r : ℝ} {g : Bend} (hR : 0 < R)
    (ht : g.T = N*(R+r)) (hi : N*|-R| ∈ g.interval) : N*r ∈ g.interval := by
  rw [abs_neg,abs_of_pos hR] at hi
  rw [show N*r = g.T-N*R by rw [ht]; ring]
  exact g.opposite hi

def cap₁ : Link :=
  ⟨.first,p₁,(fun a => angle (n₁ a)),false,(-1),fun _ => by
    unfold p₁ p₀ arcEnd
    fun_prop⟩

def inner₁ : Link := { cap₁ with role := .second, direction := 1 }

theorem cap₁_aligned : Aligned cap₁ := by
  intro a β ho hb N R r g hn hR hr _ _ ht hg hi
  change N*|r| ∈ g.interval at hi
  rw [abs_of_pos hr] at hi
  exact (trap₁ hn hR hr ho hb ht hg hi).1

theorem inner₁_aligned : Aligned inner₁ := by
  intro a β ho hb N R r g hn hR hr _ _ ht hg hi
  exact (trap₁ hn hR hr ho hb ht hg (first_interval hR ht hi)).2

def cap₂ : Link :=
  ⟨.first,p₂,(fun a => angle (n₂ a)),false,1,fun _ => by
    unfold p₂ p₁ p₀ arcEnd
    fun_prop⟩

def inner₂ : Link := { cap₂ with role := .second, direction := -1 }

theorem cap₂_aligned : Aligned cap₂ := by
  intro a β ho hb N R r g hn hR hr _ _ ht hg hi
  change N*|r| ∈ g.interval at hi
  rw [abs_of_pos hr] at hi
  exact (trap₂ hn hR hr ho hb ht hg hi).1

theorem inner₂_aligned : Aligned inner₂ := by
  intro a β ho hb N R r g hn hR hr _ _ ht hg hi
  exact (trap₂ hn hR hr ho hb ht hg (first_interval hR ht hi)).2

def cap₃ : Link :=
  ⟨.first,p₃,(fun a => angle (n₃ a)),false,(-1),fun _ => by
    unfold p₃ p₂ p₁ p₀ arcEnd
    fun_prop⟩

def inner₃ : Link := { cap₃ with role := .second, direction := 1 }

theorem cap₃_aligned : Aligned cap₃ := by
  intro a β ho hb N R r g hn hR hr _ _ ht hg hi
  change N*|r| ∈ g.interval at hi
  rw [abs_of_pos hr] at hi
  exact (trap₃ hn hR hr ho hb ht hg hi).1

theorem inner₃_aligned : Aligned inner₃ := by
  intro a β ho hb N R r g hn hR hr _ _ ht hg hi
  exact (trap₃ hn hR hr ho hb ht hg (first_interval hR ht hi)).2

end UniqueCFT.Entropy.Repair.Join
end
