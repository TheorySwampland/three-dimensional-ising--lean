module

public import StressTensor.IsingIII.FieldIdentity.Candidate
public import UniqueCFT.Conformal.Diamond.DilationAction
import Mathlib.Tactic.NormNum

/-! # Dilation of a dimension-three vacuum insertion -/

@[expose] public section
noncomputable section

namespace StressTensor.IsingIII.FieldIdentity

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (JointField WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum
open scoped Topology SchwartzMap

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ}
    {Λ : Type*} {J : JointField 2 (GNS.space R) Λ} {S : JointField.TensorLabel 2 Λ}

/-- At dimension three the field weight cancels the volume change in the
covariance law. The density-normalized window contributes the inverse cube. -/
theorem Candidate.scaled_apply (s : Candidate J S) (h : IsMagneticCFTLimit ν z μ R Δ)
    (i j : Fin 3) (f : RealTest)
    (hs : ∀ r : ℝ, 0 < r →
      J.Scales (Diamond.dilationUnitary h.2.1.reconstruction h.2.2.1.1 r) r 3 (S i j))
    {r : ℝ} (hr : 0 < r) :
    (J.act (S i j) (JointField.complexify (Diamond.scaleTest 0 (Real.log r) f)) J.vacuum).val =
      (r ^ 3)⁻¹ • Diamond.dilationUnitary h.2.1.reconstruction h.2.2.1.1 r
        (J.act (S i j) (JointField.complexify f) J.vacuum).val := by
  have hv : Diamond.dilationUnitary h.2.1.reconstruction h.2.2.1.1 r J.vacuum.val =
      J.vacuum.val := by rw [s.vacuum, Diamond.dilationUnitary_vacuum]
  let g := JointField.complexify (Diamond.scaleTest 0 (Real.log r) f)
  have hg (x : Point 2) : (((r ^ 3 : ℝ) : ℂ) • g) x =
      (r ^ ((3 : ℝ) - ((2 : ℕ) + 1 : ℝ)) : ℝ) * JointField.complexify f (r⁻¹ • x) := by
    rw [smul_apply, smul_eq_mul]
    change ((r ^ 3 : ℝ) : ℂ) * (Diamond.scaleTest 0 (Real.log r) f x : ℂ) =
      ((r ^ ((3 : ℝ) - ((2 : ℕ) + 1 : ℝ)) : ℝ) : ℂ) * (f (r⁻¹ • x) : ℂ)
    rw [Diamond.scaleTest, mul_zero, Real.exp_zero, one_smul, Real.exp_log hr,
      Diamond.pushScale_apply hr, ← Complex.ofReal_mul, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ hr.ne'), one_mul]
    norm_num
  have he := (hs r hr).2 (JointField.complexify f) _ hg J.vacuum J.vacuum hv
  rw [map_smul, LinearMap.smul_apply, Submodule.coe_smul, Complex.coe_smul] at he
  rw [he, inv_smul_smul₀ (pow_ne_zero _ hr.ne')]

/-- The unit-mass shrinking window recovers the candidate point after
one unit of heat evolution. -/
theorem Candidate.scaled_limit (s : Candidate J S) (h : IsMagneticCFTLimit ν z μ R Δ)
    (i j : Fin 3)
    (hs : ∀ r : ℝ, 0 < r →
      J.Scales (Diamond.dilationUnitary h.2.1.reconstruction h.2.2.1.1 r) r 3 (S i j))
    {f : RealTest} (hf : HasCompactSupport ⇑f) (hm : ∫ x, f x = 1) :
    Tendsto (fun r : ℝ => (timeHeat R).T 1
      ((r ^ 3)⁻¹ • Diamond.dilationUnitary h.2.1.reconstruction h.2.2.1.1 r
        (J.act (S i j) (JointField.complexify f) J.vacuum).val))
      (𝓝[>] 0) (𝓝 (s.points i j)) := by
  refine (s.damped_unit i j hf hm).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  rw [s.scaled_apply h i j f hs hr]

end StressTensor.IsingIII.FieldIdentity
