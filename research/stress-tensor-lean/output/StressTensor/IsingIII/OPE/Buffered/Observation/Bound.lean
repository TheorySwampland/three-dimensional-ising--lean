module

public import StressTensor.IsingIII.OPE.Buffered.Observation.Basic
public import StressTensor.IsingIII.OPE.Buffered.Angular
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Ring

/-! Angular extraction for bounded matrix elements. Both readings use
the same two vectors, so the operator integral passes through one
continuous linear functional and the error costs at most two norms. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE.Buffered.Observation

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily JointField)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime (SeparatedKernel)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.OperatorProduct
  (pair polarized)
open UniqueCFT
open UniqueCFT.Diamond.Domain.Magnetic.Plane (foot)
open scoped Topology InnerProductSpace

variable {Λ : Type*} {n : ℕ}
    {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ C : ℝ} {p₀ : NormalizationTest} {a : ℕ → ℝ}
    {h : IsMagneticCFTLimit ν z μ R Δ} {ha : IsVanishingMesh a}
    {ℓ : ℝ × ℝ} {T : StressInsertion}

/-- A common bound on both exterior vectors gives one scale for every
center, background, direction and admissible angular law. -/
theorem bounded_readings (D : RealTime.Source h p₀ ha) (M : RealTime.Unit.Model μ R p₀)
    (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C)
    {d : ℝ} (hd : 0 < d) (B : ℝ) (hB : 0 < B) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ (K : SeparatedKernel Λ) (σ : Λ)
      (τ : JointField.TensorLabel 2 Λ) (l : Fin n → Λ)
      (x : Config 2 n) (p : Point 2) (ξ η : GNS.space R),
      ‖ξ‖ ≤ B → ‖η‖ ≤ B →
      (∀ e, radius e = 1 → pair Δ K σ l x p e r =
        ⟪ξ, dampedPair D M (foot p) e d d r η⟫_ℂ) →
      (∀ e, radius e = 1 → polarized K τ l x p e =
        ⟪ξ, D.bare M (foot p) (Matrix.vecMulVec e e) hd hd η⟫_ℂ) →
      AtScale Δ C K σ τ l x p r ε := by
  have hB₂ : 0 < B ^ 2 := pow_pos hB _
  filter_upwards [uniform_angular_damped D hℓ hT hd (div_pos hε hB₂)]
    with r hr K σ τ l x p ξ η hξ hη hp ht
  intro e he ω hω hu hm
  obtain ⟨hi, hb⟩ := hr M (foot p) e he d d le_rfl le_rfl ω hω hu hm
  let P := fun u => dampedPair D M (foot p) u d d r
  let S := D.bare M (foot p) (Matrix.vecMulVec e e) hd hd
  let L : (GNS.space R →L[ℂ] GNS.space R) →L[ℝ] ℂ :=
    ((innerSL ℂ ξ).comp (ContinuousLinearMap.apply ℂ (GNS.space R) η)).restrictScalars ℝ
  have hP (u : Point 2) (hu' : radius u = 1) : pair Δ K σ l x p u r = L (P u) := hp u hu'
  have hS : polarized K τ l x p e = L S := ht e he
  have hae : (fun u => pair Δ K σ l x p u r) =ᵐ[ω] fun u => L (P u) := hu.mono hP
  have hmean : (∫ u, pair Δ K σ l x p u r ∂ω) = L (∫ u, P u ∂ω) :=
    (integral_congr_ae hae).trans (L.integral_comp_comm hi)
  refine ⟨(L.integrable_comp hi).congr hae.symm, ?_⟩
  let E := (r ^ 3)⁻¹ • (P e - ∫ u, P u ∂ω) - (-(3 * Δ) / (8 * Real.pi * C)) • S
  have heq : L E = (L (P e) - L (∫ u, P u ∂ω)) / (r : ℂ) ^ 3 -
      ((-(3 * Δ) / (8 * Real.pi * C) : ℝ) : ℂ) * L S := by
    unfold E
    rw [map_sub, map_smul, map_sub, map_smul, Complex.real_smul, Complex.real_smul,
      Complex.ofReal_inv, Complex.ofReal_pow, div_eq_inv_mul _ ((r : ℂ) ^ 3)]
  rw [hP e he, hmean, hS, ← heq]
  calc
    ‖L E‖ ≤ ‖ξ‖ * ‖E η‖ := norm_inner_le_norm (𝕜 := ℂ) ξ (E η)
    _ ≤ B * (‖E‖ * B) := mul_le_mul hξ
      ((E.le_opNorm η).trans (mul_le_mul_of_nonneg_left hη (norm_nonneg _)))
      (norm_nonneg _) hB.le
    _ = ‖E‖ * B ^ 2 := by ring
    _ < ε := (lt_div_iff₀ hB₂).mp hb

#check @bounded_readings
#print axioms bounded_readings

end StressTensor.IsingIII.OPE.Buffered.Observation
end
