module

public import StressTensor.Unitarity.Tensor
public import StressTensor.Shear.Turn
import Mathlib.Tactic.Module

/-! The radial tensor on a shear eigenvector. Off-diagonal components
are genuine coordinate exchanges of the input. The diagonal difference
is the reading in the actual tilted frame. -/

@[expose] public section
noncomputable section
namespace StressTensor.Unitarity

open UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {m : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p m μ)
    (hcf : IsConformalField μ Δ) {x : Space μ}

def frame (h : Shear.Sector hμ x) (hm : Mode hcf.1 3 x) : Fin 3 → Fin 3 → Space μ :=
  shearTensor hμ hcf ⟨x, h.primary hm le_rfl⟩

variable (h : Shear.Sector hμ x) (hm : Mode hcf.1 3 x)

theorem frame_01 : frame hμ hcf h hm 0 1 = x := rfl

theorem frame_02 :
    frame hμ hcf h hm 0 2 = reflect hμ (axis 2 - axis 1) x := by
  let u : prim hμ hcf.1 3 := ⟨x,h.primary hm le_rfl⟩
  exact (Shear.exchange_eq hμ hcf (by decide : (1:Fin 3) ≠ 2) u h
    (sector_orbit hμ hcf u h le_rfl).zz).symm

theorem frame_12 :
    frame hμ hcf h hm 1 2 = reflect hμ (axis 2 - axis 0) x := by
  let u : prim hμ hcf.1 3 := ⟨x,h.primary hm le_rfl⟩
  exact (Shear.exchange_eq hμ hcf (by decide : (0:Fin 3) ≠ 2) u h
    (sector_orbit hμ hcf u h le_rfl).yy).symm

theorem frame_tilt :
    frame hμ hcf h hm 0 0 - frame hμ hcf h hm 1 1 =
      (2:ℝ) • reflect hμ Shear.tilt x := by
  let u : prim hμ hcf.1 3 := ⟨x,h.primary hm le_rfl⟩
  have ht : reflect hμ Shear.tilt x = -(1/2:ℝ) • (J hμ hcf 3 0 1 u).val :=
    Shear.tilt_eq hμ hcf u h (sector_orbit hμ hcf u h le_rfl).xx
  rw [ht, smul_smul, show (2:ℝ) * -(1/2) = -1 by norm_num, neg_one_smul]
  exact congrArg Subtype.val ((rotations hμ hcf 3).diagonal_difference u)

theorem frame_primary (i j : Fin 3) :
    Primary hμ hcf.1 3 (frame hμ hcf h hm i j) :=
  shearTensor_primary hμ hcf _ _ _

theorem frame_symmetric (i j : Fin 3) :
    frame hμ hcf h hm i j = frame hμ hcf h hm j i :=
  shearTensor_symmetric hμ hcf _ _ _

theorem frame_trace : (∑ i, frame hμ hcf h hm i i) = 0 :=
  shearTensor_trace hμ hcf _

theorem frame_divergence (i : Fin 3) :
    (∑ j, descendant hμ hcf.1 3 (axis j) (frame hμ hcf h hm j i)) = 0 :=
  shearTensor_divergence hμ hcf _ h i

end StressTensor.Unitarity
end
