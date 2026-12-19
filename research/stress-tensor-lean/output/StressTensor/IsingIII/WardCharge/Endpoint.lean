module

public import StressTensor.IsingIII.WardCharge.Magnetic
public import StressTensor.IsingIII.WardCharge.Fusion
import StressTensor.Primary.Similarity

/-! Geometry of a fusing magnetic pair at full separation. Both
endpoints remain in a region of constant cutoff for all small radii,
whether that value is zero or one. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology ContDiff

open DilationCharge

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {Δ C : ℝ} {ℓ : ℝ × ℝ} {T : StressInsertion}
    {k m : ℕ} {x : Config 2 k} {y : Config 2 m}
    {χ : RealTest} {p q e f : Point 2} {b c : ℝ}

theorem separated_ends (hs : IsSeparated (Fin.cons q x) y) (he : radius e = 1) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, IsSeparated x (ends y q e r) := by
  have ht : Tendsto (fun r : ℝ => r / 2) (𝓝[>] 0) (𝓝[>] 0) := by
    simpa only [inv_mul_eq_div] using
      UniqueCFT.tendsto_pos_mul_zero (inv_pos.mpr (show (0 : ℝ) < 2 from zero_lt_two))
  exact ht.eventually (Primary.pair_separated hs he)

theorem near_ends (hq : (χ : Point 2 → ℝ) =ᶠ[𝓝 q] fun _ => b) (e : Point 2) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      ((χ : Point 2 → ℝ) =ᶠ[𝓝 (q + (r / 2) • e)] fun _ => b) ∧
      ((χ : Point 2 → ℝ) =ᶠ[𝓝 (q - (r / 2) • e)] fun _ => b) := by
  have ht : Tendsto (fun r : ℝ => (r / 2) • e) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((show Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) from
      nhdsWithin_le_nhds).div_const 2).smul_const e
  have h₁ := (tendsto_const_nhds (x := q)).add ht
  have h₂ := (tendsto_const_nhds (x := q)).sub ht
  rw [add_zero] at h₁
  rw [sub_zero] at h₂
  exact (h₁.eventually hq.eventuallyEq_nhds).and (h₂.eventually hq.eventuallyEq_nhds)

theorem ConstantNear.tail (h : ConstantNear χ (Fin.cons q x)) : ConstantNear χ x :=
  fun i => h i.succ

theorem integrable_ends (hT : IsStressEnergyTensor ν z μ Δ ℓ T C)
    (hs : IsSeparated (Fin.cons q x) y) (hc : HasCompactSupport (χ : Point 2 → ℝ))
    (hx : ConstantNear χ (Fin.cons q x)) (hy : ConstantNear χ y)
    (p : Point 2) (A : Fin k → Tensor) (he : radius e = 1) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, Integrable (integrand T.kernel x (ends y q e r) A χ p) volume := by
  obtain ⟨b,hb⟩ := hx 0
  rw [Fin.cons_zero] at hb
  filter_upwards [separated_ends hs he, near_ends hb e] with r hr h
  exact integrand_integrable hT.smooth hc
    (separated_window hr hx.tail ((hy.cons h.2).cons h.1) p) A

/-- The integrated and unintegrated difference laws have the same
coefficient, even if the shrinking pair lies inside the cutoff. -/
theorem pair_charge_limit (hT : IsStressEnergyTensor ν z μ Δ ℓ T C)
    (hU : UniformFusion Δ T.kernel c)
    (hs : IsSeparated (Fin.cons q x) y) (hc : HasCompactSupport (χ : Point 2 → ℝ))
    (hx : ConstantNear χ (Fin.cons q x)) (hy : ConstantNear χ y)
    (p : Point 2) (A : Fin k → Tensor) (he : radius e = 1) (hf : radius f = 1) :
    Tendsto (fun r : ℝ =>
      (chargePair Δ T.kernel x y A χ p q e r - chargePair Δ T.kernel x y A χ p q f r) / r ^ 3)
      (𝓝[>] 0) (𝓝 (c * charge T.kernel (Fin.cons q x) y
        (Fin.cons (Primary.shear e f) A) χ p)) := by
  have hw := separated_window hs hx hy p
  exact tendsto_chargePair hU hT.separatedLimit (strainWindow_test hc p).1
    (strainWindow_continuous hc p) hw he hf (integrable_ends hT hs hc hx hy p A he)
    (integrable_ends hT hs hc hx hy p A hf) (integrand_integrable hT.smooth hc hw _)

end StressTensor.IsingIII.WardCharge
end
