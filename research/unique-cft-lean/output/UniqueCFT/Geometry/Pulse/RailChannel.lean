module

public import UniqueCFT.Geometry.Pulse.RailPair
import Mathlib.Tactic.Linarith

/-!
A pointwise criterion for the whole of an open set to lie in a
channel. Both null slices and both profile tests are made in the
original coordinates.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse

open Set Filter
open scoped Topology

open Wedge Metric

variable {a L : ℝ} {p q : Point}


namespace Rails

variable {U : Set Point}

theorem test_upper (s : Rails a L) (hp : p ∈ s.channel) (x : ℝ) :
    spacelike p (0, x, s.g x) := by
  have hh : s.g x < p.2.2 + (p.2.1 - x) ^ 2 / p.1 := lt_cover hp.1 x
  rw [← sub_lt_iff_lt_add', lt_div_iff₀ (pos_of_mem hp.1)] at hh
  simp only [spacelike]
  linarith only [hh]

theorem test_lower (s : Rails a L) (hp : p ∈ s.channel) (x : ℝ) :
    spacelike p (a, x, s.k x) := by
  have he : reflect (shiftRail a p) ∈ region (-s.k) := hp.2
  have hq : 0 < -(p.1 - a) := pos_of_mem he
  have hh : -s.k x < -p.2.2 + (p.2.1 - x) ^ 2 / -(p.1 - a) := lt_cover he x
  rw [← sub_lt_iff_lt_add', lt_div_iff₀ hq] at hh
  simp only [spacelike]
  linarith only [hh]

theorem subset_channel (s : Rails a L) (hU : IsOpen U)
    (hq : ∀ p ∈ U, 0 < p.1 ∧ p.1 < a)
    (hu : ∀ p ∈ U, ∀ x, spacelike p (0,x,s.g x))
    (hl : ∀ p ∈ U, ∀ x, spacelike p (a,x,s.k x)) :
    U ⊆ s.channel := by
  have h₁ : U ⊆ region s.g := by
    refine interior_maximal ?_ hU
    intro p hp
    refine ⟨(hq p hp).1, ?_⟩
    intro x
    change s.g x ≤ p.2.2 + (p.2.1 - x) ^ 2 / p.1
    rw [← sub_le_iff_le_add', le_div_iff₀ (hq p hp).1]
    have he := hu p hp x
    simp only [spacelike] at he
    linarith only [he]
  have h₂ : U ⊆ s.lowerInterior := by
    have e : s.lowerInterior = interior ((reflect ∘ shiftRail a) ⁻¹' raw (-s.k)) := by
      let g : Point ≃ₜ Point :=
        { toFun := reflect ∘ shiftRail a
          invFun := shiftRail (-a) ∘ reflect
          left_inv := by intro x; simp [shiftRail, reflect]
          right_inv := by intro x; simp [shiftRail, reflect]
          continuous_toFun := continuous_reflect.comp (continuous_shiftRail _)
          continuous_invFun := (continuous_shiftRail _).comp continuous_reflect }
      exact g.preimage_interior _
    rw [e]
    refine interior_maximal ?_ hU
    intro p hp
    have hq' : 0 < -(p.1-a) := neg_pos.mpr (sub_neg.mpr (hq p hp).2)
    refine ⟨hq', ?_⟩
    intro x
    change -s.k x ≤ -p.2.2 + (p.2.1 - x) ^ 2 / -(p.1 - a)
    rw [← sub_le_iff_le_add', le_div_iff₀ hq']
    have he := hl p hp x
    simp only [spacelike] at he
    linarith only [he]
  exact subset_inter h₁ h₂

end Rails

end UniqueCFT.Geometry.Pulse
end
