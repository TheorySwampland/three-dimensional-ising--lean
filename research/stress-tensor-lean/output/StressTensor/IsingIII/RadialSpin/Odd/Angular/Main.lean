module

public import StressTensor.IsingIII.RadialSpin.Odd.Angular.Band
public import StressTensor.IsingIII.RadialSpin.Odd.Angular.Descendant
public import StressTensor.IsingIII.RadialSpin.Odd.Speed
import StressTensor.Unitarity.Main
import Mathlib.Tactic.Linarith

/-! On the magnetic spin-even subspace, energy below m + 1 excludes
every angular frequency of absolute value at least m. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd

open UniqueCFT.Radial StressTensor.Separation StressTensor.Unitarity
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hcf : IsConformalField μ Δ)

theorem primary_band {d b : ℝ} {x : Space μ} (hb : 1 ≤ b) (hd : d < b + 1)
    (hx : Primary hμ hcf.1 d x) : x ∈ angularSpace hμ b := by
  have := prim_finite hμ hcf d
  have hs := strict_speed (rotations hμ hcf d) (rotations_positive hμ hcf d) hb hd
  intro F
  exact turn_band_of_speed hμ hcf (by decide : (0 : Fin 3) ≠ 1) hs ⟨x, hx⟩ F

/-- An even parent contributing a nonzero descendant has energy above
one. Hence the preceding integer cutoff is still positive at each step. -/
theorem even_angular {d : ℝ} {m : ℕ} {x : Space μ}
    (hm : 1 ≤ m) (hd : 0 < d) (hb : d < (m : ℝ) + 1)
    (he : UniqueCFT.Radial.Even hμ x) (hx : Mode hcf.1 d x) :
    x ∈ angularSpace hμ (m : ℝ) := by
  induction m generalizing d x with
  | zero => omega
  | succ m ih =>
    rcases le_or_gt d 1 with h | h
    · rw [hx.even_zero hμ hd h he]
      exact Submodule.zero_mem _
    refine even_mode_induction hμ hcf _ he hx
      (fun _ hy _ => primary_band hμ hcf (by exact_mod_cast hm) hb hy) ?_
    intro w hw hw' hl v
    rw [Nat.cast_succ] at hb ⊢
    have hm' : 1 ≤ m := Nat.cast_pos.mp (show (0 : ℝ) < m by linarith only [hb, hl])
    exact descendant_band hμ hcf hw
      (ih hm' (sub_pos.mpr h) (by linarith only [hb]) hw' hw) v

end StressTensor.IsingIII.RadialSpin.Odd
end
