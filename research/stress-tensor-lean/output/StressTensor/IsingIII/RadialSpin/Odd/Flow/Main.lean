module

public import StressTensor.IsingIII.RadialSpin.Odd.Flow.Separation
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Ring

/-! The local dilation moves the inner points and contributes their magnetic
weights. Its velocity is zero on the outer points. Radial time contracts
the positions, so the derivative is the negative of the Ward charge. -/

@[expose] public section
namespace StressTensor.IsingIII.RadialSpin.Odd

open Filter QFTInfra.Foundation UniqueCFT.Radial WardCharge
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology

variable {χ : RealTest} {n m : ℕ} {y : Config 2 n} {z' : Config 2 m}
    {ν : CriticalState} {z : ℝ → NormalizationFactor} {η : FieldLaw}
    {Δ C : ℝ} {ℓ : ℝ × ℝ} {T : StressInsertion}

private theorem flow_one (hχ : Cutoff χ) {x : Point 2} (hx : x ∈ inside (1/16)) :
    (χ : Point 2 → ℝ) =ᶠ[𝓝 x] fun _ => 1 :=
  hχ.one x (le_trans (show radius x ≤ 1/16 from le_of_lt hx) (by norm_num))

private theorem flow_zero (hχ : Cutoff χ) {x : Point 2} (hx : x ∈ outside 1) :
    (χ : Point 2 → ℝ) =ᶠ[𝓝 x] fun _ => 0 :=
  hχ.zero x (le_trans (show (1 : ℝ)/4 ≤ 1 by norm_num) (le_of_lt hx))

private theorem flow_path (hχ : Cutoff χ)
    (hi : ∀ i, y i ∈ inside (1/16)) (ho : ∀ j, z' j ∈ outside 1) :
    HasDerivAt (fun t : ℝ => Fin.append (fun i => Real.exp (-t) • y i) z')
      (-motion (velocity χ 0 hχ.compact) (Fin.append y z')) 0 := by
  refine hasDerivAt_pi.mpr fun i => ?_
  cases i using Fin.addCases with
  | left i =>
    have hm : motion (velocity χ 0 hχ.compact) (Fin.append y z') (Fin.castAdd m i) = y i := by
      funext j
      simp only [motion, Fin.append_left, velocity_apply, Pi.zero_apply, sub_zero,
        (flow_one hχ (hi i)).eq_of_nhds, mul_one]
    simp only [Fin.append_left, Pi.neg_apply, hm]
    simpa only [neg_zero, Real.exp_zero, one_mul, neg_smul, one_smul] using
      ((hasDerivAt_id' (0 : ℝ)).fun_neg.exp.smul_const (y i))
  | right j =>
    have hm : motion (velocity χ 0 hχ.compact) (Fin.append y z') (Fin.natAdd n j) = 0 := by
      funext i
      simp only [motion, Fin.append_right, velocity_apply, Pi.zero_apply,
        (flow_zero hχ (ho j)).eq_of_nhds, mul_zero]
    simp only [Fin.append_right, Pi.neg_apply, hm, neg_zero]
    exact hasDerivAt_const 0 (z' j)

private theorem flow_divergence (hχ : Cutoff χ)
    (hi : ∀ i, y i ∈ inside (1/16)) (ho : ∀ j, z' j ∈ outside 1) :
    (∑ i, divergence (velocity χ 0 hχ.compact) (Fin.append y z' i)) = (n : ℝ) * 3 := by
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right,
    fun i => divergence_local hχ.compact 0 (flow_one hχ (hi i)),
    fun j => divergence_local hχ.compact 0 (flow_zero hχ (ho j)),
    mul_one, mul_zero, Finset.sum_const_zero, add_zero, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Infinitesimal radial evolution of a finite inner magnetic product against
an arbitrary separated outer magnetic product, allowing either product to be empty. -/
theorem flow_derivative (hT : IsStressEnergyTensor ν z η Δ ℓ T C) (hχ : Cutoff χ)
    (hy : Function.Injective y) (hz : Function.Injective z')
    (hi : ∀ i, y i ∈ inside (1/16)) (ho : ∀ j, z' j ∈ outside 1) :
    HasDerivAt (fun t : ℝ => (Real.exp (-t) ^ Δ) ^ n *
      magneticKernel T.kernel (n+m) (Fin.append (fun i => Real.exp (-t) • y i) z'))
      (-(charge (k := 0) T.kernel Fin.elim0 (Fin.append y z') Fin.elim0 χ 0)) 0 := by
  have ha := flow_append_injective hy hz hi ho
  have hk : DifferentiableAt ℝ (magneticKernel T.kernel (n+m))
      (Fin.append (fun i => Real.exp (-(0 : ℝ)) • y i) z') := by
    simpa only [neg_zero, Real.exp_zero, one_smul] using
      (magnetic_smooth hT.magnetic ha).differentiableAt (by simp)
  have hd := hk.hasFDerivAt.comp_hasDerivAt 0 (flow_path hχ hi ho)
  have hw := ((hasDerivAt_id' (0 : ℝ)).fun_neg.exp.rpow_const (p := Δ)
    (Or.inl (Real.exp_pos _).ne')).fun_pow n
  refine (hw.fun_mul hd).congr_deriv ?_
  rw [charge_action hT hχ.compact ha (flow_append_window hχ hy hz hi ho), action,
    flow_divergence hχ hi ho]
  simp only [neg_zero, Real.exp_zero, Real.one_rpow, one_pow, Function.comp_apply,
    one_smul, map_neg]
  ring

end StressTensor.IsingIII.RadialSpin.Odd
