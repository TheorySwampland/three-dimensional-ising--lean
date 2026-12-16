module

public import UniqueCFT.Entropy.Pulse.Variation.Narrow
public import UniqueCFT.Entropy.Pulse.Variation.Lift
import Mathlib.Tactic.Linarith

/-! Intermediate Lipschitz heights in a one-sided change give
admissible indices in the same physical family. The admissibility
condition of the larger endpoint is preserved. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Variation

open Geometry.Pulse Geometry.Pulse.Layer PulseWord Set

variable {R h τ k : ℝ} {s : Speed R h τ k} {p q : Path}
    {a b t : ℝ} {j m n : Index s p q} {i : Bool} {y : ℝ → ℝ}

namespace Inside

theorem same_fixed (hm : Inside j i a b t m) (hn : Inside j i a b t n) :
    m.val (!i) = n.val (!i) := hm.fixed.trans hn.fixed.symm

theorem order (hm : Inside j i a b t m) (hn : Inside j i a b t n)
    (hle : m.val i ≤ n.val i) : m ≤ n := by
  intro x
  by_cases hx : x = i
  · exact hx.symm ▸ hle
  have he : x = !i := by cases i <;> cases x <;> simp_all only [Bool.not_true,Bool.not_false,
    not_true_eq_false]
  rw [he,hm.same_fixed hn]

theorem between (hm : Inside j i a b t m) (hn : Inside j i a b t n)
    (he : Path.endpoint p = Path.endpoint q)
    (h₁ : m.val i ≤ y) (h₂ : y ≤ n.val i) (hy : Lip y) :
    ∃ z : Index s p q, Inside j i a b t z ∧ z.val i = y := by
  let g : Shape := fun k => if k = i then y else j.val k
  have hg : g i = y := ite_eq_left rfl
  have hfixed : g (!i) = j.val (!i) := by cases i <;> simp [g]
  have hle : g ≤ j.val := by
    intro k
    by_cases hh : k = i
    · subst k
      exact hg.le.trans (h₂.trans (hn.le i))
    exact (ite_eq_right hh).le
  have hout (x : ℝ) (hx : x ∉ Icc a b) : y x = j.val i x :=
    le_antisymm ((h₂ x).trans_eq (hn.outside x hx)) ((hm.outside x hx).symm.trans_le (h₁ x))
  have aux (w : Path) (hj : Outward s w j.val) (hmp : Outward s p m.val ∨ Outward s q m.val)
      (hw : Path.endpoint w = Path.endpoint p) : Outward s w g := by
    refine ⟨fun k => ?_,hle.trans hj.le,fun k => ?_⟩
    · by_cases hh : k = i
      · subst k; rwa [hg]
      have hz : g k = j.val k := ite_eq_right hh
      rw [hz]
      exact hj.lip k
    · by_cases hh : k = i
      · subst k
        rw [hg]
        have hml : ∃ ε : ℝ, 0 < ε ∧ ∀ x, x ≤ ε ∨ offset R h τ k w i - ε ≤ x →
            m.val i x = curve s w i x :=
          hmp.elim (fun h => near_of_endpoint h hw i)
            (fun h => near_of_endpoint h (hw.trans he) i)
        obtain ⟨ε,hε,hl⟩ := hml
        obtain ⟨η,hη,hu⟩ := hj.near i
        refine ⟨min ε η,lt_min hε hη,fun x hx => ?_⟩
        have h₃ := hl x (hx.imp (fun h => h.trans (min_le_left _ _))
          (fun h => (sub_le_sub_left (min_le_left _ _) _).trans h))
        have h₄ := hu x (hx.imp (fun h => h.trans (min_le_right _ _))
          (fun h => (sub_le_sub_left (min_le_right _ _) _).trans h))
        exact le_antisymm (((h₂ x).trans (hn.le i x)).trans_eq h₄) (h₃.symm.trans_le (h₁ x))
      have hz : g k = j.val k := ite_eq_right hh
      rw [hz]
      exact hj.near k
  have hz : Outward s p g ∨ Outward s q g :=
    j.property.imp (fun hj => aux p hj m.property rfl) (fun hj => aux q hj m.property he.symm)
  refine ⟨⟨g,hz⟩,⟨hle,hfixed,?_,?_⟩,hg⟩
  · simpa only [hg] using hout
  · intro x hx
    change t ≤ g i x
    rw [hg]
    exact (hm.floor x hx).trans (h₁ x)

end Inside

end UniqueCFT.Entropy.Pulse.Variation
end
