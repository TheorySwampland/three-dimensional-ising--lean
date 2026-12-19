module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.MagneticPair.Definition
import StressTensor.IsingIII.OPE.Direction
import StressTensor.IsingIII.OPE.Transfer
import UniqueCFT.Analysis.Multiplicative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The direction-dependent part of a normalized magnetic pair in a
separated mixed background, expressed using the full separation. -/

@[expose] public section
namespace QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.MagneticPair

open QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open Filter
open StressTensor.IsingIII.OPE
open scoped Topology

/-- The cubic pair difference reads the stress of the given realization
for any two unit directions. -/
theorem tendsto_magnetic_pair_difference (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (μ : FieldLaw) (R : WightmanFamily 2) (Δ : ℝ) (h : IsMagneticCFTLimit ν z μ R Δ)
    (ℓ : ℝ × ℝ) (hD : 0 < ℓ.1) (hF : 0 < ℓ.2) (T : StressInsertion) (C : ℝ)
    (hC : 0 < C) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C)
    {k m : ℕ} (x : Config 2 k) (y : Config 2 m) (p : Point 2)
    (hs : IsSeparated (Fin.cons p x) y) (A : Fin k → Tensor) (e f : Point 2)
    (he : radius e = 1) (hf : radius f = 1) :
    Tendsto (fun r : ℝ =>
      (normalizedPair Δ T.kernel x y A p e r - normalizedPair Δ T.kernel x y A p f r) / r ^ 3)
      (𝓝[>] 0) (𝓝 (-(3 * Δ) / (8 * Real.pi * C) *
        T.kernel (k + 1) m (Fin.cons p x) y
          (Fin.cons (Matrix.vecMulVec e e - Matrix.vecMulVec f f) A))) := by
  have hhalf : Tendsto (fun r : ℝ => r / 2) (𝓝[>] 0) (𝓝[>] 0) := by
    simpa only [inv_mul_eq_div] using
      UniqueCFT.tendsto_pos_mul_zero (inv_pos.mpr (show (0 : ℝ) < 2 from zero_lt_two))
  have ht := tendsto_pair (fusion_of_stress h ⟨hD,hF⟩ hT) x y p hs A e f he hf
  have hlim := (ht.comp hhalf).div_const 8
  have hcoef (v : ℝ) : -(3 * Δ) / (Real.pi * C) * v / 8 =
      -(3 * Δ) / (8 * Real.pi * C) * v := by
    field_simp [hC.ne', Real.pi_pos.ne']
  rw [hcoef] at hlim
  refine hlim.congr fun r => ?_
  simp only [Function.comp_apply, StressTensor.Primary.pair, normalizedPair,
    mul_div_cancel₀ r two_ne_zero, sub_sub_sub_cancel_right, div_pow, div_div_eq_mul_div]
  ring

end QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.MagneticPair
