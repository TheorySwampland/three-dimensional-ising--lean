module

public import UniqueCFT.Lattice.Even.Grid
import Mathlib.MeasureTheory.Function.Floor

/-! A centered sampler in the parity class of a specified site. This
allows a different parity class at every insertion and every mesh. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Sampling

open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D

variable {a : ℝ}

/-- Center the spacing-two grid on z and round in its coordinates. -/
def parityGrid (ha : 0 < a) (z : Site) : Grid a where
  site x i := z i + 2 * ⌊(x i / a - z i + 1) / 2⌋
  measurable := Measurable.of_eval fun _ => by fun_prop
  close x := by
    apply (pi_norm_le_iff_of_nonneg ha.le).mpr
    intro i
    let r := ⌊(x i / a - z i + 1) / 2⌋
    obtain ⟨h₁, h₂⟩ := Int.floor_eq_iff.mp (show ⌊(x i / a - z i + 1) / 2⌋ = r from rfl)
    have hl := (le_div_iff₀ ha).mp (show (z i : ℝ) + 2 * r - 1 ≤ x i / a by linarith)
    have hu := (div_lt_iff₀ ha).mp (show x i / a < (z i : ℝ) + 2 * r + 1 by linarith)
    change |a * ((z i + 2 * r : ℤ) : ℝ) - x i| ≤ a
    push_cast
    rw [abs_le]
    constructor <;> linarith

theorem parityGrid_even (ha : 0 < a) (z : Site) (x : Point 2) (i : Fin 3) :
    Even ((parityGrid ha z).site x i - z i) := by
  change Even (z i + 2 * ⌊(x i / a - z i + 1) / 2⌋ - z i)
  rw [add_sub_cancel_left]
  exact even_two_mul _

theorem parityGrid_center (ha : 0 < a) (z : Site) :
    (parityGrid ha z).site (latticePoint a z) = z := by
  funext i
  change z i + 2 * ⌊(a * (z i : ℝ) / a - z i + 1) / 2⌋ = z i
  rw [mul_div_cancel_left₀ _ ha.ne', sub_self, zero_add,
    show ⌊(1 : ℝ) / 2⌋ = 0 by rw [Int.floor_eq_iff]; norm_num]
  simp

end UniqueCFT.Sampling
end
