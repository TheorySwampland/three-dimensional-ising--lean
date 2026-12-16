module

public import UniqueCFT.Conformal.Radial.Level
public import UniqueCFT.Conformal.Radial.EvenGap
public import UniqueCFT.Lattice.Report.Null.Parity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The actual spin and central inversion on each radial level.
Below and including level two the spin-even and inversion-odd
projection vanishes. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open _root_.UniqueCFT.Radial
open scoped TensorProduct

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {Δ d : ℝ} (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hcf : IsConformalField μ Δ)

def levelSpin (d : ℝ) : Module.End ℝ (level hcf.1 d) where
  toFun x := ⟨spin hμ x.val,(mem_level_iff hμ hcf).mpr
    (((mem_level_iff hμ hcf).mp x.property).spin_mode hμ)⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

def levelInvert (d : ℝ) : Module.End ℝ (level hcf.1 d) where
  toFun x := ⟨invert hμ x.val,(mem_level_iff hμ hcf).mpr
    (((mem_level_iff hμ hcf).mp x.property).invert_mode hμ)⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

theorem levelSpin_val (x : level hcf.1 d) : (levelSpin hμ hcf d x).val = spin hμ x.val := rfl

theorem levelInvert_val (x : level hcf.1 d) :
    (levelInvert hμ hcf d x).val = invert hμ x.val := rfl

include hμ in
theorem negative_level (hd : d < 0) (x : level hcf.1 d) : x = 0 := by
  apply Subtype.ext
  change x.val = 0
  by_contra hn
  have ht := (S hcf.1 1).le_of_opNorm_le (S_contract hcf.1 1) x.val
  have hx := (mem_level_iff hμ hcf).mp x.property 1 zero_le_one
  rw [hx,neg_one_mul,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] at ht
  exact (Real.one_lt_exp_iff.mpr (neg_pos.mpr hd)).not_ge
    (le_of_mul_le_mul_right ht (norm_pos_iff.mpr hn))

theorem odd_projection (hd : d ≤ 2) (x : level hcf.1 d) (he : Even hμ x.val) :
    x - levelInvert hμ hcf d x = 0 := by
  let y := x - levelInvert hμ hcf d x
  have hy : y.val = x.val - invert hμ x.val := rfl
  apply Subtype.ext
  refine ((mem_level_iff hμ hcf).mp y.property).even_odd_zero hμ hd ?_ ?_
  · unfold Radial.Even at *
    rw [hy,map_sub,spin_invert,he]
  unfold InversionOdd
  rw [hy,map_sub,invert_twice,neg_sub]

end UniqueCFT.Report.Null
end
