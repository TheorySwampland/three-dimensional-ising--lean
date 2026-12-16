module

public import UniqueCFT.Lattice.Mixing.ShellStack
public import UniqueCFT.Lattice.ExternalField.PlaneLayer

/-!
# Uniform odds cost of a separating shell

The only lower scale is the initial clearance. The comparison permits
arbitrary real background fields, so it remains valid after any additional
spin pattern has been fixed.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.PlaneShell

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open Record

theorem exists_background_shell (ν : CriticalState) :
    ∃ C a₀ : ℝ, 0 < C ∧ 8 ≤ a₀ ∧
      ∀ (n : ℕ) (ω : Circle × ℂ) (x y l t a : ℝ), 0 ≤ l → 0 ≤ t → a₀ ≤ a →
      ∀ S T : Finset ↥(box n), (∀ i ∈ S, 0 ≤ i.val 0) →
      (∀ i ∈ S, H i.val ≤ max l t + 13 * a ∧ |r ω x y l t i.val| ≤ 13 * a + H i.val) →
      (∀ i ∈ S, ∀ j ∈ T, a + H i.val ≤ 32 * (latticeRadius (j.val - i.val) : ℝ)) →
      BackgroundBound S T (Real.exp (C * (1 + max l t / a))) := by
  obtain ⟨b, C, _, hC, h⟩ := exists_layer_bound ν
  refine ⟨15 * C, max 8 b, by positivity, le_max_left _ _, ?_⟩
  intro n ω x y l t a hl ht ha S T hhalf hsize hsep
  have ha' : 0 < a := (lt_max_of_lt_left (by norm_num : (0 : ℝ) < 8)).trans_le ha
  refine stack_background hl ha' hC.le hhalf hsize hsep ?_
  intro s hs P
  exact h n ω x y l t s hl ht ((le_max_right _ _).trans (ha.trans hs)) P T

end UniqueCFT.PlaneShell

end
