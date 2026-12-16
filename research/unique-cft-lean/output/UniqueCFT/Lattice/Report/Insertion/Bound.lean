module

public import UniqueCFT.Lattice.Report.ReverseBound
import Mathlib.Tactic.Linarith

/-! A decay estimate with spare exponential weight gives the modulus
required by the finite and limiting reverse transfers. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open QFTModel.Ising3D Radial

variable {A : Type} {w : Weight} {C r : ℝ} {f : (Site → A) → ℝ}

theorem Projection.Decay.boxBound (hf : Projection.Decay r C f) (hr : w.value^2*r < 1) :
    BoxBound w C f := by
  refine ⟨hf.nonneg,hf.bound,?_⟩
  intro m x y hxy
  have hs : w.value ≤ w.value^2 := by nlinarith only [w.lo]
  have he : r ≤ w.value⁻¹ := by
    rw [← one_div,le_div_iff₀ w.pos,mul_comm]
    exact (mul_le_mul_of_nonneg_right hs hf.pos.le).trans hr.le
  exact (hf.vary m x y hxy).trans (mul_le_mul_of_nonneg_left
    ((pow_le_pow_of_le_one hf.pos.le hf.lt.le (Nat.le_succ m)).trans
      (pow_le_pow_left₀ hf.pos.le he _)) hf.nonneg)

end UniqueCFT.Report
end
