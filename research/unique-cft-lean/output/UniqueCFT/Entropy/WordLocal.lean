module

public import UniqueCFT.Entropy.WordFrame
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local changes and the affine cost of opposite swaps

The only comparisons assumed here concern complete horizontal paths. A common
completion yields a difference on open paths and its telescoping rule.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord

variable {J : PulseWord → ℝ} {p q r : PulseWord}

/-- The change from replacing a segment is independent of the surrounding
path whenever the segment endpoints agree and both completed paths are
pure translations. Values of `J` away from pure translations are irrelevant. -/
def Locality (J : PulseWord → ℝ) : Prop :=
  ∀ {p q : PulseWord}, Same p q → ∀ u v u' v' : PulseWord,
    Pure (u ++ p ++ v) → Pure (u ++ q ++ v) →
    Pure (u' ++ p ++ v') → Pure (u' ++ q ++ v') →
    J (u ++ p ++ v) - J (u ++ q ++ v) =
      J (u' ++ p ++ v') - J (u' ++ q ++ v')

/-- The canonical difference, used on pairs with a common endpoint. -/
def delta (J : PulseWord → ℝ) (p q : PulseWord) : ℝ :=
  J (mirror (pad p ++ p)) - J (pad p ++ q ++ (pad p ++ p).reverse)

/-- A single common completion may be chosen for any comparison. -/
theorem Locality.delta_eq (h : Locality J) (hpq : Same p q)
    (u v : PulseWord) (hp : Pure (u ++ p ++ v)) :
    delta J p q = J (u ++ p ++ v) - J (u ++ q ++ v) :=
  h hpq (pad p) (pad p ++ p).reverse u v
    (pure_complete p) ((hpq.wrap _ _).pure (pure_complete p))
    hp ((hpq.wrap u v).pure hp)

theorem Locality.delta_add (h : Locality J) (hpq : Same p q) (hqr : Same q r) :
    delta J p q + delta J q r = delta J p r := by
  have hq := (hpq.wrap (pad p) (pad p ++ p).reverse).pure (pure_complete p)
  rw [h.delta_eq hqr _ _ hq]
  exact sub_add_sub_cancel _ _ _

theorem Locality.delta_wrap (h : Locality J) (hpq : Same p q) (u v : PulseWord) :
    delta J (u ++ p ++ v) (u ++ q ++ v) = delta J p q := by
  let w := u ++ p ++ v
  let a := pad w ++ u
  let b := v ++ (pad w ++ w).reverse
  have hp : Pure (a ++ p ++ b) := by
    simpa only [mirror, w, a, b, List.append_assoc] using pure_complete w
  rw [h.delta_eq hpq a b hp]
  simp only [delta, mirror, w, a, b, List.append_assoc]

/-- The two local swaps occur on opposite sides of the middle word. -/
def swapCost (J : PulseWord → ℝ) (w : PulseWord) : ℝ :=
  delta J (xy ++ w ++ yx) (yx ++ w ++ xy)

/-- Change the right pair of blocks first, then the left pair. -/
theorem Locality.swapCost_xy (h : Locality J) (u v : PulseWord) :
    swapCost J (u ++ xy ++ v) = swapCost J u + swapCost J v := by
  have ha := (same_pair v).wrap (xy ++ u) []
  have hb := (same_pair u).wrap [] (v ++ xy)
  simp only [List.append_assoc, List.nil_append, List.append_nil] at ha hb
  have e₁ := h.delta_wrap (same_pair v) (xy ++ u) []
  have e₂ := h.delta_wrap (same_pair u) [] (v ++ xy)
  simp only [List.append_assoc, List.nil_append, List.append_nil] at e₁ e₂
  rw [add_comm]
  simpa only [swapCost, List.append_assoc, e₁, e₂] using (h.delta_add ha hb).symm

/-- The other order gives the same additive law with `yx` in the middle. -/
theorem Locality.swapCost_yx (h : Locality J) (u v : PulseWord) :
    swapCost J (u ++ yx ++ v) = swapCost J u + swapCost J v := by
  have ha := (same_pair u).wrap [] (v ++ yx)
  have hb := (same_pair v).wrap (yx ++ u) []
  simp only [List.append_assoc, List.nil_append, List.append_nil] at ha hb
  have e₁ := h.delta_wrap (same_pair u) [] (v ++ yx)
  have e₂ := h.delta_wrap (same_pair v) (yx ++ u) []
  simp only [List.append_assoc, List.nil_append, List.append_nil] at e₁ e₂
  simpa only [swapCost, List.append_assoc, e₁, e₂] using (h.delta_add ha hb).symm

theorem Locality.swapCost_eq (h : Locality J)
    (hx : p.count true = q.count true) (hy : p.count false = q.count false) :
    swapCost J p = swapCost J q :=
  eq_of_counts (swapCost J) (fun u v => (h.swapCost_xy u v).trans
    (h.swapCost_yx u v).symm) hx hy

/-- Subtracting the empty-word cost yields an additive function on words. -/
theorem Locality.swapCost_append (h : Locality J) (u v : PulseWord) :
    swapCost J (u ++ v) + swapCost J [] = swapCost J u + swapCost J v := by
  rw [← h.swapCost_xy u v, ← h.swapCost_xy (u ++ v) []]
  apply h.swapCost_eq <;> simp <;> omega

def slope (J : PulseWord → ℝ) (i : Bool) : ℝ := swapCost J [i] - swapCost J []

theorem Locality.swapCost_nil (h : Locality J) :
    swapCost J [] = slope J true + slope J false := by
  have h₁ := h.swapCost_append [true] [false]
  have h₂ := h.swapCost_xy [] []
  change swapCost J xy + _ = _ at h₁
  change swapCost J xy = _ at h₂
  unfold slope
  linarith only [h₁, h₂]

/-- No assumption on the symmetry of the two pulses is needed. -/
theorem Locality.swapCost_affine (h : Locality J) (w : PulseWord) :
    swapCost J w = slope J true * (w.count true + 1 : ℝ) +
      slope J false * (w.count false + 1 : ℝ) := by
  induction w with
  | nil => simpa using h.swapCost_nil
  | cons i w ih =>
    have he : swapCost J (i :: w) = slope J i + swapCost J w := by
      have hh := h.swapCost_append [i] w
      change swapCost J (i :: w) + _ = _ at hh
      unfold slope
      linarith only [hh]
    rw [he, ih]
    cases i <;> simp <;> ring

end UniqueCFT.Entropy.PulseWord
end
