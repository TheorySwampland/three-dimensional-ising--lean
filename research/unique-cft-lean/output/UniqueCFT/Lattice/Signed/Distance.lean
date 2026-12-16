module

public import UniqueCFT.Lattice.Signed.ScaleChoice
public import UniqueCFT.Lattice.ExternalField.Uniform
import Mathlib.Tactic.FieldSimp

/-!
# The middle separation scale

An approximation enlarges the inner radius to 3n and reduces the outer
radius to floor(m/2). These fixed changes are absorbed by monotonicity
of the unnormalized susceptibility.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.SignedPivot

open Mixing Filter IsingI.BoxHit QFTModel.Ising3D
open scoped Topology

def amplitude (ν : CriticalState) (n m : ℕ) := Real.sqrt (density ν m / density ν n)

variable (ν : CriticalState) {n m : ℕ}

theorem amplitude_pos (hn : 0 < n) (hm : 0 < m) : 0 < amplitude ν n m :=
  Real.sqrt_pos.mpr (div_pos (density_pos ν hm) (density_pos ν hn))

theorem amplitude_sq (hn : 0 < n) (hm : 0 < m) :
    amplitude ν n m ^ 2 = density ν m / density ν n :=
  Real.sq_sqrt (div_nonneg (density_pos ν hm).le (density_pos ν hn).le)

theorem density_half (hm : 2 ≤ m) : density ν (m/2) ≤ 27 * density ν m := by
  have hs : 0 < m/2 := by omega
  have hl : 0 < m := by omega
  have hh := IsingI.Record.susceptibility_mono ν (show m/2 ≤ m by omega)
  have he : (m:ℝ) ≤ 3 * ((m/2 : ℕ):ℝ) := by exact_mod_cast (show m ≤ 3*(m/2) by omega)
  have hm' := (density_pos ν hl).le
  unfold density at *
  rw [div_le_iff₀ (by positivity)]
  refine hh.trans ?_
  have hg := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg m) he 3) hm'
  rw [div_mul_cancel₀ _ (by positivity),mul_pow] at hg
  exact hg.trans_eq (by ring)

theorem amplitude_shift (hn : 0 < n) (hm : 2 ≤ m) :
    amplitude ν (3*n) (m/2) ≤ 27 * amplitude ν n m := by
  have h := density_pos ν hn
  have h' := density_pos ν (show 0 < m by omega)
  have h₃ := density_pos ν (show 0 < 3*n by omega)
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (amplitude_pos ν hn (by omega : 0 < m)).le)
  rw [amplitude_sq _ (by omega) (by omega),mul_pow,amplitude_sq _ hn (by omega),
    ← mul_div_assoc,div_le_div_iff₀ h₃ h]
  exact (mul_le_mul (density_half ν hm) (density_triple ν hn) h.le (by positivity)).trans_eq
    (by ring)

variable {n m : ℕ → ℕ}

theorem eventually_multiple (hn : Tendsto n atTop atTop)
    (hm : Tendsto (fun j => (m j:ℝ) / n j) atTop atTop) (k : ℕ) :
    ∀ᶠ j in atTop, k * n j ≤ m j := by
  filter_upwards [hn.eventually (eventually_gt_atTop 0),hm.eventually
    (eventually_ge_atTop (k:ℝ))] with j h₁ h₂
  have ht := (le_div_iff₀ (by positivity : 0 < (n j:ℝ))).mp h₂
  exact_mod_cast ht

theorem far_tendsto (hn : Tendsto n atTop atTop)
    (hm : Tendsto (fun j => (m j:ℝ) / n j) atTop atTop) : Tendsto m atTop atTop :=
  tendsto_atTop_mono' _ ((eventually_multiple hn hm 1).mono fun _ hj => (one_mul _).ge.trans hj) hn

theorem amplitude_tendsto (hn : Tendsto n atTop atTop)
    (hm : Tendsto (fun j => (m j:ℝ) / n j) atTop atTop) :
    Tendsto (fun j => amplitude ν (n j) (m j)) atTop (𝓝 0) := by
  obtain ⟨A,hA,h⟩ := IsingI.Shell.density_ratio ν
  have ht : Tendsto (fun j => A * ((n j:ℝ)/m j)) atTop (𝓝 0) := by
    simpa only [Pi.inv_apply,inv_div,mul_zero] using hm.inv_tendsto_atTop.const_mul A
  have hr : Tendsto (fun j => Real.sqrt (A * ((n j:ℝ)/m j))) atTop (𝓝 0) :=
    by simpa only [Real.sqrt_zero] using ht.sqrt
  refine squeeze_zero' (Eventually.of_forall fun _ => Real.sqrt_nonneg _) ?_ hr
  filter_upwards [hn.eventually (eventually_gt_atTop 0),eventually_multiple hn hm 1] with j hj he
  rw [one_mul] at he
  exact Real.sqrt_le_sqrt ((div_le_iff₀ (density_pos ν hj)).mpr (h _ _ hj he))

end UniqueCFT.SignedPivot
end
