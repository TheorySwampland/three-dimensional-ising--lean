module

public import StressTensor.IsingIII.TTT.Wick.Spin.PathGamma
public import StressTensor.IsingIII.TTT.Wick.Radial

/-! Curves lifting coordinate lines under similarities and Kelvin
inversion. The lifted spin frames are differentiated entry by entry. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.Wick.Spin

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.TwoPoint
open UniqueCFT Filter
open scoped Topology

theorem path_affine (n : Point 2) {r : ℝ} (hr : 0 < r) (v x : Point 2) :
    PathAt (fun z => r • (inversionMatrix n).mulVec z + v) (fun _ => affine n r) x := by
  intro i
  let w := r⁻¹ • (inversionMatrix n).transpose.mulVec (Pi.single i 1)
  have hQ : inversionMatrix n * (inversionMatrix n).transpose = 1 := by
    by_cases hn : n = 0
    · simp [hn, inversionMatrix]
    · rw [reflection_symm, reflection_sq hn]
  refine ⟨fun t => x + t • w, by simp, Eventually.of_forall ?_, ?_, ?_⟩
  · intro t
    dsimp only [w]
    rw [mulVec_add, mulVec_smul, mulVec_smul, mulVec_mulVec, hQ, one_mulVec, smul_add,
      smul_comm r t, smul_inv_smul₀ hr.ne', add_right_comm]
  · simpa only [one_smul, affine, w] using ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add x
  · intro a b
    exact hasDerivAt_const _ _

private theorem kelvin_frame {z : Point 2} (hz : z ≠ 0) :
    (kelvin (Kelvin.inv z)).U = gamma ((radius z)⁻¹ ^ 3 • z) := by
  change (radius (Kelvin.inv z) : ℂ) • gamma (Kelvin.inv z) = _
  rw [Kelvin.radius_inv hz, Kelvin.inv, gamma_smul, gamma_smul, smul_smul,
    ← Complex.ofReal_mul, ← inv_pow, ← pow_succ' (radius z)⁻¹ 2]

/-- Differentiating the inverse-cube vector avoids any complex
differentiability assumption on the spinor frame. -/
private theorem inverse_cube_slope {x : Point 2} (hx : x ≠ 0) (i : Index) :
    HasDerivAt (fun t => (radius (shift (Kelvin.inv x) i t))⁻¹ ^ 3 • shift (Kelvin.inv x) i t)
      (radius x ^ 3 • (Pi.single i 1 : Point 2) - (3 * x i * radius x) • x) 0 := by
  have hv := inv_ne hx
  have hr := radius_pos_of_ne _ hx
  have hd := (radius_deriv hv i).fun_inv (by
    rw [shift_zero]
    exact (radius_pos_of_ne _ hv).ne')
  apply ((hd.fun_pow 3).fun_smul (shift_deriv (Kelvin.inv x) i)).congr_deriv
  rw [shift_zero, Kelvin.radius_inv hx, inv_inv, Kelvin.inv, Pi.smul_apply, smul_eq_mul,
    smul_smul, sub_eq_add_neg, ← neg_smul]
  congr 2
  norm_num
  field_simp

private theorem kelvin_slope {x : Point 2} (hx : x ≠ 0) (i : Index) :
    Slope (fun t => (kelvin (Kelvin.inv (shift (Kelvin.inv x) i t))).U) ((kelvin x).dU i) := by
  have hg := gamma_slope (inverse_cube_slope hx i)
  rw [sub_eq_add_neg, ← neg_smul, gamma_add, gamma_smul, gamma_smul, Complex.ofReal_neg,
    neg_smul, ← sub_eq_add_neg] at hg
  intro a b
  refine (hg a b).congr_of_eventuallyEq ?_
  filter_upwards [(shift_deriv (Kelvin.inv x) i).continuousAt.eventually_ne
    (show shift (Kelvin.inv x) i 0 ≠ 0 by rw [shift_zero]; exact inv_ne hx)] with t ht
  rw [kelvin_frame ht]

theorem path_kelvin {x : Point 2} (hx : x ≠ 0) : PathAt Kelvin.inv kelvin x := by
  intro i
  refine ⟨fun t => Kelvin.inv (shift (Kelvin.inv x) i t),
    by simp only [shift_zero, Kelvin.inv_inv],
    Eventually.of_forall (fun t => Kelvin.inv_inv _), ?_, kelvin_slope hx i⟩
  have hv : shift (Kelvin.inv x) i 0 ≠ 0 := by rw [shift_zero]; exact inv_ne hx
  have hd := (Kelvin.inv_smooth hv).differentiableAt (by simp)
  apply (hd.hasFDerivAt.comp_hasDerivAt 0 (shift_deriv (Kelvin.inv x) i)).congr_deriv
  change _ = radius x ^ 2 • (inversionMatrix x).transpose.mulVec (Pi.single i 1)
  rw [Primary.Cocycle.inv_differential hv, shift_zero, ← radius_sq, Kelvin.radius_inv hx,
    inv_pow, inv_inv, reflection_inv hx, reflection_symm]

end StressTensor.IsingIII.TTT.Wick.Spin
end
