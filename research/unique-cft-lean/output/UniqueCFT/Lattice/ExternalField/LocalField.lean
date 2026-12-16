module

public import UniqueCFT.Lattice.ExternalField.Separator
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

/-!
# Locality of the two-block cross ratio

Changing the field on a set separated from the far block by the near
block only rescales rows. The analogous change beyond the far block
only rescales columns. Consequently a band can be estimated using its
own local fields without conditioning on fields outside the band.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open scoped Classical
open ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS

variable {V : Type*} [Fintype V] (J : V → V → ℝ) (g f : V → ℝ)
    (S T X : Finset V)

theorem blockWeight_swap (u : ↥S → Bool) (v : ↥T → Bool) :
    blockWeight J g T S v u = blockWeight J g S T u v := by
  rw [blockWeight_eq_weightSum, blockWeight_eq_weightSum, Set.inter_comm]

private theorem local_tilt (he : ∀ i ∉ X, g i = f i) :
    ∃ R : (↥X → Bool) → ℝ, ∀ σ,
      mass J g σ = mass J f σ * R (fun x : ↥X => σ x.val) := by
  let F : (V → Bool) → ℝ := fun σ => Real.exp (∑ i, (g - f) i * sgn (σ i))
  have hF : SpinLocal X F := by
    intro σ τ hστ
    apply congrArg Real.exp
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ X
    · rw [hστ i hi]
    · simp [he i hi]
  refine ⟨fun u => F (extendSpin X u), ?_⟩
  intro σ
  change mass J g σ = mass J f σ * F (extendSpin X (fun x : ↥X => σ x.val))
  rw [hF.factor σ]
  exact (congrArg (fun k => mass J k σ) (show g = f + (g - f) by abel)).trans
    (mass_field_add J f (g - f) σ)

private theorem tilted_table (R : (↥X → Bool) → ℝ)
    (hR : ∀ σ, mass J g σ = mass J f σ * R (fun x : ↥X => σ x.val))
    (u : ↥S → Bool) (v : ↥T → Bool) :
    blockWeight J g S T u v = ∑ a, pinnedBlockWeight J f X T S u a v * R a := by
  simp only [pinnedBlockWeight, blockWeight, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases hs : (fun x : ↥S => σ x.val) = u <;>
    by_cases ht : (fun y : ↥T => σ y.val) = v <;> simp [hs, ht, hR σ]

private theorem tilted_part (R : (↥X → Bool) → ℝ)
    (hR : ∀ σ, mass J g σ = mass J f σ * R (fun x : ↥X => σ x.val))
    (u : ↥S → Bool) :
    pinnedPart J g S u = ∑ a, blockWeight J f X S a u * R a := by
  simp only [pinnedPart, pinnedMass, blockWeight, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases hs : (fun x : ↥S => σ x.val) = u <;> simp [patternEvent, hs, hR σ]

/-- The row multiplier is the ratio of the unnormalized one-block
marginals. This identity is valid even for nonferromagnetic couplings. -/
theorem blockWeight_row_factor (hsep : Separates J X S T) (he : ∀ i ∉ X, g i = f i)
    (u : ↥S → Bool) (v : ↥T → Bool) :
    blockWeight J g S T u v =
      (pinnedPart J g S u / pinnedPart J f S u) * blockWeight J f S T u v := by
  obtain ⟨R, hR⟩ := local_tilt J g f X he
  have hp := pinnedPart_pos J f S u
  field_simp
  rw [tilted_table J g f S T X R hR, tilted_part J g f S X R hR,
    Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [mul_right_comm, pinnedBlockWeight_mul_part J f X S T hsep, mul_right_comm]

/-- A field change screened by the row block leaves the comparison
constant unchanged. -/
theorem crossRatioBound_of_row_field (hsep : Separates J X S T) (he : ∀ i ∉ X, g i = f i)
    {C : ℝ} (h : CrossRatioBound (blockWeight J f S T) C) :
    CrossRatioBound (blockWeight J g S T) C := by
  have hr := h.reweight (fun u => pinnedPart J g S u / pinnedPart J f S u) (fun _ => 1)
    (fun u => (div_pos (pinnedPart_pos J g S u) (pinnedPart_pos J f S u)).le)
    (fun _ => zero_le_one)
  intro u u' v v'
  simpa only [blockWeight_row_factor J g f S T X hsep he, mul_one] using hr u u' v v'

theorem crossRatioBound_of_column_field (hsep : Separates J X T S) (he : ∀ i ∉ X, g i = f i)
    {C : ℝ} (h : CrossRatioBound (blockWeight J f S T) C) :
    CrossRatioBound (blockWeight J g S T) C := by
  have ht : CrossRatioBound (blockWeight J f T S) C := by
    intro v v' u u'
    simpa only [blockWeight_swap J f S T] using h.transpose v v' u u'
  have hg := crossRatioBound_of_row_field J g f T S X hsep he ht
  intro u u' v v'
  simpa only [blockWeight_swap J g S T] using hg.transpose u u' v v'

/-- Both exterior fields may be changed simultaneously. It is enough to
estimate the transition table with the fields on the band itself. -/
theorem crossRatioBound_of_local_field (Y : Finset V) (hX : Separates J X S T)
    (hY : Separates J Y T S) (he : ∀ i ∉ X, i ∉ Y → g i = f i)
    {C : ℝ} (h : CrossRatioBound (blockWeight J f S T) C) :
    CrossRatioBound (blockWeight J g S T) C := by
  let k : V → ℝ := fun i => if i ∈ X then g i else f i
  apply crossRatioBound_of_column_field J g k S T Y hY
  · intro i hi
    by_cases hx : i ∈ X
    · exact (ite_eq_left hx).symm
    · exact (he i hx hi).trans (ite_eq_right hx).symm
  · exact crossRatioBound_of_row_field J k f S T X hX (fun i hi => ite_eq_right hi) h

end UniqueCFT.Mixing
end
