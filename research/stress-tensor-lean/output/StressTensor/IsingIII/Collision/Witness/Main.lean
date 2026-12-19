module

public import StressTensor.IsingIII.Collision.Witness.Principal
public import StressTensor.IsingIII.Collision.Profile.Main
import Mathlib.Tactic.Linarith

/-! The reflected collision profile has a nonzero principal coefficient
at the fixed four-block configuration in every derivative order. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Collision.Witness

open Filter QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open EvenOrder
open scoped ContDiff Topology

/-- Explicit coefficient at the witness configuration, including the
normalization of the midpoint derivative. -/
theorem principal_value (n : ℕ) (Δ C : ℝ) :
    principal n (profile Δ C) base =
      Complex.ofReal (-(27 * Δ ^ 2 / (256 * Real.pi ^ 2 * C))) *
        (↑(∏ i ∈ Finset.range n, (1 - 2 * Δ - 2 * (i : ℝ))) *
          ↑(radius (base 1) ^ (1 - 2 * Δ - 2 * (n : ℝ)))) := by
  have h := principal_base (f := profile Δ C) (s := 1 - 2 * Δ)
    (c := -(27 * Δ ^ 2 / (256 * Real.pi ^ 2 * C)))
    (fun _ hu => Profile.smooth Δ C (Profile.axial_mem hu))
    (fun _ hu => Profile.center_formula Δ C hu) n
  rwa [jet_power base_mem.1 null_sq, show phase null (base 1) = 1 by
    simp [phase, null, base, Fin.sum_univ_three], one_pow, mul_one] at h

/-- The exponent is negative, so none of the successive radial factors
vanish. The axial midpoint derivative supplies a nonzero real multiplier. -/
theorem principal_ne (n : ℕ) {Δ C : ℝ} (hΔ : 1 / 2 < Δ) (hC : 0 < C) :
    principal n (profile Δ C) base ≠ 0 := by
  obtain ⟨c, hc, he⟩ := Profile.center (show 0 < Δ by linarith) hC
  have hf (u : Point 2) (hu : u ≠ 0) :
      ContDiffAt ℝ ∞ (profile Δ C) (Function.update base 1 u) :=
    Profile.smooth Δ C (Profile.axial_mem hu)
  have hp : phase null (base 1) ≠ 0 := by simp [phase, null, base, Fin.sum_univ_three]
  have hs : 1 - 2 * Δ < 0 := by linarith
  rw [principal_base hf he n]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hc)
    (jet_power_ne_zero base_mem.1 null_sq hp n hs.ne (hs.trans (by norm_num)))

end StressTensor.IsingIII.Collision.Witness
end
