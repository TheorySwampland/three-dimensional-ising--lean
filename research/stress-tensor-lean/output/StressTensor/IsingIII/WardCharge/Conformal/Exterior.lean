module

public import StressTensor.IsingIII.WardCharge.Conformal.Difference
import StressTensor.IsingIII.WardCharge.Conformal.ExteriorForm
import StressTensor.IsingIII.WardCharge.Conformal.Limit
import StressTensor.IsingIII.WardCharge.Conformal.PairLimit

/-! Extend the Ward identity by one stress at a point where the cutoff
vanishes locally. Local integral curves transfer the derivative of the
exact pair observables using only limits of their Ward readings. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Conformal

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConformalCharge
open scoped Topology ContDiff

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {Δ C : ℝ} {ℓ : ℝ × ℝ} {T : StressInsertion}
    {k m : ℕ} {x : Config 2 k} {y : Config 2 m} {q e f : Point 2}
    {χ : RealTest} {c : ℝ}

private theorem exterior_shear (hT : IsStressEnergyTensor ν z μ Δ ℓ T C)
    (hU : UniformFusion Δ T.kernel c) (hc : c ≠ 0) (hW : LocalWard Δ T.kernel k)
    (hs : IsSeparated (Fin.cons q x) y) (hχ : HasCompactSupport (χ : Point 2 → ℝ))
    (hq : (χ : Point 2 → ℝ) =ᶠ[𝓝 q] fun _ => 0)
    (hx : ConstantNear χ x) (hy : ConstantNear χ y)
    (A : Fin k → Tensor) (g : Generator) (he : radius e = 1) (hf : radius f = 1) :
    charge T.kernel (Fin.cons q x) y (Fin.cons (Primary.shear e f) A) g χ =
      localAction Δ T.kernel (Fin.cons q x) y (Fin.cons (Primary.shear e f) A) g χ := by
  let B := Primary.shear e f
  let F := fun z : Position k m => T.kernel (k+1) m (Fin.cons q z.1) z.2 (Fin.cons B A)
  have hD := head_drift hT.smooth hs hq.eq_of_nhds A B g
  have hF : ∀ᶠ z in 𝓝 (x,y),
      Tendsto (fun r : ℝ => pairDifference Δ T.kernel A q e f r z)
        (𝓝[>] 0) (𝓝 (c * F z)) :=
    (nearby_head hs).mono fun _ hz => tendsto_pair hU hz A he hf
  have hQ := tendsto_chargePair hU hT.separatedLimit hT.smooth hχ hs (hx.cons hq) hy g A he hf
  have hP := tendsto_potentialPair hU hT.smooth hs hq g A he hf
  have h := transfer_derivative (F := pairDifference Δ T.kernel A q e f)
    (G := responseDifference Δ T.kernel A g χ q e f)
    ((drift_smooth g χ).of_le (by simp)).contDiffAt (hD.1.const_mul c) hF (hQ.sub hP)
    (difference_drift hT.smooth hW hs hχ hq hx hy A g he hf)
  rw [fderiv_const_mul hD.1, smul_apply, smul_eq_mul, hD.2] at h
  apply mul_left_cancel₀ hc
  rw [localAction, mul_add]
  exact (eq_add_of_sub_eq h.symm)

/-- No component restriction remains on the new stress. -/
theorem exterior_ward (hT : IsStressEnergyTensor ν z μ Δ ℓ T C)
    (hU : UniformFusion Δ T.kernel c) (hc : c ≠ 0) (hW : LocalWard Δ T.kernel k)
    (hs : IsSeparated (Fin.cons q x) y) (hχ : HasCompactSupport (χ : Point 2 → ℝ))
    (hq : (χ : Point 2 → ℝ) =ᶠ[𝓝 q] fun _ => 0)
    (hx : ConstantNear χ x) (hy : ConstantNear χ y)
    (A : Fin k → Tensor) (B : Tensor) (g : Generator) :
    charge T.kernel (Fin.cons q x) y (Fin.cons B A) g χ =
      localAction Δ T.kernel (Fin.cons q x) y (Fin.cons B A) g χ := by
  have hw := separated_window hs (hx.cons hq) hy g
  exact action_of_shear hT.smooth hT.symmetricTraceless hs hq.eq_of_nhds hw
    (fun _ => integrand_integrable hT.smooth (window_test g hχ) hw _)
    (fun _ _ he hf => exterior_shear hT hU hc hW hs hχ hq hx hy A g he hf) B

end StressTensor.IsingIII.WardCharge.Conformal
end
