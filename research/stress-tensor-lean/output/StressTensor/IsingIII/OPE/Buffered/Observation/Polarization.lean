module

public import StressTensor.IsingIII.OPE.Buffered.Observation.Basic
public import StressTensor.IsingIII.OPE.Buffered.Angular
public import StressTensor.IsingIII.RealTime.Form
import Mathlib.Data.Matrix.Basis

/-! The inverse Wick factors in the Euclidean reading cancel the
phases of the nine real-time stress components. -/

@[expose] public section
namespace StressTensor.IsingIII.OPE.Buffered.Observation

open QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily JointField)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor (IsMagneticCFTLimit)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime
  (SeparatedKernel stressComponent wickFactor)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.OperatorProduct (polarized)
open UniqueCFT
open UniqueCFT.Diamond.Domain.Magnetic.Plane (foot)
open scoped InnerProductSpace

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    {h : IsMagneticCFTLimit ν z μ R Δ} {p₀ : NormalizationTest} {ha : IsVanishingMesh a}
    {Λ : Type*} {n : ℕ}

/-- Assemble the Euclidean polarization as one matrix element with
the same two exterior vectors and the same heat gaps. -/
theorem polarized_eq (D : RealTime.Source h p₀ ha) (M : RealTime.Unit.Model μ R p₀)
    {K : SeparatedKernel Λ} {τ : JointField.TensorLabel 2 Λ} {l : Fin n → Λ}
    {x : Config 2 n} {p : Point 2} {d : ℝ} (hd : 0 < d) (ξ η : GNS.space R)
    (hc : ∀ i j : Fin 3, K (n + 1) (Fin.cons (τ i j) l) (Fin.cons p x) =
      ⟪ξ, D.gap M (foot p) i j hd hd η⟫_ℂ) (e : Point 2) :
    polarized K τ l x p e = ⟪ξ, D.bare M (foot p) (Matrix.vecMulVec e e) hd hd η⟫_ℂ := by
  have hb (A) : bareLinear D M (foot p) hd hd A = D.bare M (foot p) A hd hd := rfl
  rw [← hb, Matrix.matrix_eq_sum_single (Matrix.vecMulVec e e)]
  simp only [polarized, map_sum, sum_apply, inner_sum, Matrix.vecMulVec_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hphase : wickFactor i j = RealTime.phase i j := rfl
  have hne : RealTime.phase i j ≠ 0 :=
    norm_ne_zero_iff.mp ((RealTime.phase_norm i j).trans_ne one_ne_zero)
  have hs : Matrix.single i j (e i * e j) = (e i * e j) • RealTime.component i j := by
    rw [RealTime.component, Matrix.smul_single, smul_eq_mul, mul_one]
  rw [stressComponent, hc, D.gap_inner, hphase, inv_mul_cancel_left₀ hne, hs, map_smul,
    hb, smul_apply, ← Complex.coe_smul, inner_smul_right]

#check @polarized_eq
#print axioms polarized_eq

end StressTensor.IsingIII.OPE.Buffered.Observation
