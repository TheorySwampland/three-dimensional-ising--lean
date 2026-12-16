module

public import UniqueCFT.Geometry.Sector.Flatten
public import UniqueCFT.Geometry.Sector.Opposite
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-!
# The flat cut left by the other tips

Each tip away from the distinguished one contributes a downward
parabola. The finite maximum with the base height is continuous and
bounded. Strict comparison with its cover characterizes the required
open side exactly.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Sector

open Wedge Set

def shadow (r y B : ℝ) : Profile := fun x => B - (y-x)^2/r

theorem shadow_lt_iff {p : Point} {r y B : ℝ} (hp : 0 < p.1) (hr : 0 < r) :
    (∀ x, shadow r y B x < cover p x) ↔ spacelike p (-r,y,B) := by
  have he : spacelike p (-r,y,B) ↔ B - p.2.2 < (p.2.1-y)^2/(p.1+r) := by
    rw [lt_div_iff₀ (add_pos hp hr)]
    simp only [spacelike]
    constructor <;> intro h <;> linarith only [h]
  rw [he]
  constructor
  · intro h
    let x := (r * p.2.1 + p.1 * y) / (p.1 + r)
    have hc : (p.2.1-x)^2 / p.1 + (y-x)^2/r = (p.2.1-y)^2/(p.1+r) :=
      crossing hp hr p.2.1 y
    have hx := h x
    rw [shadow, cover] at hx
    linarith only [hx, hc]
  · intro h x
    have hx := two_squares hp hr (p.2.1-y) (x-y)
    rw [show p.2.1-y-(x-y) = p.2.1-x by ring, show (x-y)^2 = (y-x)^2 by ring] at hx
    rw [shadow, cover]
    linarith only [h, hx]

theorem exists_shadow {A B : ℝ} (ha : 0 < A) (hab : A ≤ B) {z : ℝ} {Z : Finset ℝ}
    (hz : z ∉ Z) :
    ∃ h : Profile, Continuous h ∧ (∀ y, A ≤ h y ∧ h y ≤ B) ∧
      ∀ p : Point, 0 < p.1 → ((∀ x, h x < cover p x) ↔
        A < p.2.2 ∧ ∀ t ∈ Z, spacelike p (flatten z (tip B t))) := by
  classical
  induction Z using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => A, continuous_const, fun _ => ⟨le_rfl, hab⟩, ?_⟩
    intro p hp
    simp only [Finset.notMem_empty, false_implies, implies_true, and_true]
    refine ⟨fun h => ?_, fun h x => ?_⟩
    · simpa [cover] using h p.2.1
    · exact h.trans_le (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) hp.le))
  | @insert t Z _ ih =>
    have hzt : z ≠ t := fun he => hz (he.symm ▸ Finset.mem_insert_self _ _)
    have hr : 0 < B * (t-z)^2 :=
      mul_pos (ha.trans_le hab) (sq_pos_of_ne_zero (sub_ne_zero.mpr hzt.symm))
    obtain ⟨h, hc, hh, he⟩ := ih (fun h => hz (Finset.mem_insert_of_mem h))
    let k := shadow (B*(t-z)^2) (B*(t-z)) B
    refine ⟨fun y => max (h y) (k y), hc.max (by unfold k shadow; fun_prop), ?_, ?_⟩
    · intro y
      exact ⟨(hh y).1.trans (le_max_left _ _),
        max_le (hh y).2 (sub_le_self _ (div_nonneg (sq_nonneg _) hr.le))⟩
    · intro p hp
      simp only [max_lt_iff, forall_and, he p hp, k, shadow_lt_iff hp hr,
        Finset.forall_mem_insert, flatten_tip]
      tauto

end UniqueCFT.Geometry.Sector
end
