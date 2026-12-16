module

public import UniqueCFT.Conformal.Radial.EvenGap
public import UniqueCFT.Conformal.Radial.ParityDerivative
public import UniqueCFT.Conformal.Radial.Primary
import Mathlib.Tactic.Linarith

/-! An even, inversion-invariant vector of energy at most three is
orthogonal to every first derivative from the preceding level. The
spin-even part of that level is inversion invariant by the mirror gap. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ) {hs : IsScaleCovariant μ Δ}
    {x : Space μ}

theorem Mode.invert_fixed (hw : Mode hs d x) (hd : d ≤ 2) (he : Even hμ x) :
    invert hμ x = x := by
  have hn : Mode hs d (invert hμ x - x) := by
    intro t ht
    rw [map_sub,hw.invert_mode hμ t ht,hw t ht,smul_sub]
  apply sub_eq_zero.mp
  refine hn.even_odd_zero hμ hd ?_ ?_
  · rw [Even,map_sub,spin_invert,show spin hμ x = x from he]
  · rw [InversionOdd,map_sub,invert_twice,neg_sub]

theorem Mode.primary_of_parity (hw : Mode hs d x) (hd : d ≤ 3)
    (he : Even hμ x) (hi : invert hμ x = x) : Primary hμ hs d x := by
  refine ⟨hw,?_⟩
  intro w h v
  let y := w + spin hμ w
  have hy : Mode hs (d-1) y := by
    intro t ht
    unfold y
    rw [map_add,h t ht,h.spin_mode hμ t ht,smul_add]
  have he' : Even hμ y := by
    unfold Even y
    rw [map_add,spin_twice,add_comm]
  have hi' := hy.invert_fixed hμ (by linarith only [hd]) he'
  have hz : ⟪x,descendant hμ hs (d-1) v y⟫ = 0 := by
    have hg := (invert hμ).inner_map_map x (descendant hμ hs (d-1) v y)
    rw [hi,invert_descendant,hi',inner_neg_right] at hg
    linarith only [hg]
  by_cases hf : DifferentiableAt ℝ (fun t : ℝ => fieldAt hμ hs (d-1) w (t • v)) 0
  · unfold y at hz
    rw [descendant_add_spin hμ hs _ _ _ hf,inner_add_right] at hz
    have hg := (spin hμ).inner_map_map x (descendant hμ hs (d-1) v w)
    rw [show spin hμ x = x from he] at hg
    linarith only [hz,hg]
  · rw [descendant,deriv_zero_of_not_differentiableAt hf,inner_zero_right]

theorem Mode.primary_three (hw : Mode hs 3 x) (he : Even hμ x)
    (hi : invert hμ x = x) : Primary hμ hs 3 x :=
  hw.primary_of_parity hμ le_rfl he hi

end UniqueCFT.Radial
end
