module

public import UniqueCFT.Entropy.Pulse.Variation.Shape
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Location of the altered intervals on the complete path. Positive
shoulders on each side stay positive under the horizontal translation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Variation

open Geometry.Pulse PulseWord Set

variable {R h τ k : ℝ} {s : Speed R h τ k} {l p r : Path} {f : Shape}
    {a : Rails (2*R) (duration h (l++p++r))}

theorem offset_append (R h τ k : ℝ) (w v : Path) (i : Bool) :
    offset R h τ k (w++v) i = offset R h τ k w i + offset R h τ k v i := by
  rw [offset,offset,offset,duration_append,endBend_append]
  ring

theorem bend_mark (s : Speed R h τ k) (l r : Path) :
    pathBend h τ k (l++r) (duration h l) = endBend h τ k l := by
  rw [pathBend_append,sub_self,
    (before k r s.step s.shoulder s.short (mul_pos s.shoulder s.step).le).1,add_zero]
  exact (trajectory_end k l s.step s.shoulder s.short).1

theorem top_mark (s : Speed R h τ k) (l r : Path) :
    s.top (l++r) (duration h l) = offset R h τ k l true := by
  rw [s.top_apply,bend_mark s]
  rfl

theorem bottom_mark (s : Speed R h τ k) (l r : Path) :
    s.bottom (l++r) (duration h l) = offset R h τ k l false := by
  rw [s.bottom_apply,bend_mark s,offset,orient_false,neg_mul,sub_eq_add_neg]

theorem Placed.le (ha : Placed s l p r f a) (hf : Outward s p f) :
    a.g ≤ s.upperProfile (l++p++r) ∧ s.lowerProfile (l++p++r) ≤ a.k := by
  suffices h : displaced s l p r f ≤ curve s (l++p++r) from by
    rw [ha.upper,← neg_le_neg_iff (a := a.k) (b := s.lowerProfile (l++p++r)),ha.lower]
    exact ⟨h true,h false⟩
  intro i x
  exact add_le_of_nonpos_right (sub_nonpos.mpr (hf.le i _))

theorem Outward.near_displaced (hf : Outward s p f) (l r : Path) (i : Bool) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x,
        x ≤ offset R h τ k l i + ε ∨ offset R h τ k (l++p) i - ε ≤ x →
      displaced s l p r f i x = curve s (l++p++r) i x := by
  obtain ⟨ε,hε,he⟩ := hf.near i
  refine ⟨ε,hε,fun x hx => ?_⟩
  rw [offset_append] at hx
  rw [displaced,he _ (hx.imp (fun e => by linarith only [e])
    (fun e => by linarith only [e])),sub_self,add_zero]

theorem Placed.near_upper (ha : Placed s l p r f a) (hf : Outward s p f) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x, x ≤ s.top (l++p++r) (duration h l) + ε ∨
        s.top (l++p++r) (duration h (l++p)) - ε ≤ x →
      a.g x = s.upperProfile (l++p++r) x := by
  have ht : s.top (l++p++r) (duration h l) = offset R h τ k l true := by
    rw [List.append_assoc,top_mark]
  rw [ha.upper,ht,top_mark]
  exact hf.near_displaced l r true

theorem Placed.near_lower (ha : Placed s l p r f a) (hf : Outward s p f) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x, x ≤ s.bottom (l++p++r) (duration h l) + ε ∨
        s.bottom (l++p++r) (duration h (l++p)) - ε ≤ x →
      a.k x = s.lowerProfile (l++p++r) x := by
  have ht : s.bottom (l++p++r) (duration h l) = offset R h τ k l false := by
    rw [List.append_assoc,bottom_mark]
  rw [ht,bottom_mark]
  obtain ⟨ε,hε,he⟩ := hf.near_displaced l r false
  rw [← ha.lower,curve_false] at he
  exact ⟨ε,hε,fun x hx => neg_injective (he x hx)⟩

end UniqueCFT.Entropy.Pulse.Variation
end
