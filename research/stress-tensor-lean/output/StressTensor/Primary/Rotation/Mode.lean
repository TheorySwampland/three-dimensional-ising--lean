module

public import StressTensor.Primary.Rotation.Skew
public import StressTensor.Primary.Rotation.Weak
public import StressTensor.Local.Fourier.Main
public import StressTensor.Local.Fourier.Parity

/-! Vanishing of every smooth Fourier mode for the actual full instrument.
Spin reversal removes the sine mode at each mesh, including the gain. -/

@[expose] public section
noncomputable section
namespace StressTensor.Primary.Rotation

open Filter Matrix MeasureTheory QFTInfra.Foundation UniqueCFT
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Local
open scoped Topology ContDiff

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {M : ℕ} {f g : RealTest} {A : Tensor}

open scoped RealInnerProductSpace

def Silent (Δ : ℝ) (A : Tensor) (γ : ℝ) : Prop :=
  (A.transpose = -A ∧ γ = 0) ∨ (A = 1 ∧ γ = Δ)

theorem cosine_zero (h : IsMagneticCFTLimit ν z μ R Δ) {γ : ℝ} (hA : Silent Δ A γ)
    (hf : tsupport (f : Point 2 → ℝ) ⊆ {x | ‖x‖ < (M:ℝ)}) :
    Tendsto (fun s : ℕ => ∫ y, Affine.score ν (Affine.domain s M) (Affine.strength ν s)
      (Affine.velocity A 0) (fun _ => γ) y * Real.cos ⟪y,Fourier.sample s M f⟫
      ∂reportLaw (Affine.prior ν (Affine.domain s M))
        (Affine.signal (Affine.domain s M) (Affine.strength ν s))) atTop (𝓝 0) := by
  have hp : Fourier.pairing μ f (wardTest 0 (Fourier.field M A) f + γ • f) = 0 := by
    rcases hA with ⟨hs,rfl⟩ | ⟨rfl,rfl⟩
    · exact pairing_skew h hf hs
    exact pairing_dilation h hf
  simpa only [hp,mul_zero] using Fourier.cos_gain_limit h A γ hf

theorem phase (ν : CriticalState) (D : Finset Site) (b : Site → ℝ)
    (u : Site → Point 2) (γ : Site → ℝ) (v : Affine.Space D) (a : ℝ) :
    mode (reportLaw (Affine.prior ν D) (Affine.signal D b)) (Affine.score ν D b u γ) a v =
    Real.cos a * ∫ y, Affine.score ν D b u γ y * Real.cos ⟪y,v⟫
      ∂reportLaw (Affine.prior ν D) (Affine.signal D b) := by
  let ρ := reportLaw (Affine.prior ν D) (Affine.signal D b)
  have : IsProbabilityMeasure ρ := probability_report _ _
    (Affine.prior_nonneg ν D) (Affine.prior_total ν D)
  have hs : MemLp (Affine.score ν D b u γ) 2 ρ :=
    score_memLp _ _ _ (Affine.prior_nonneg ν D) (Affine.prior_total ν D)
  have hc : MemLp (fun y => Real.cos ⟪y,v⟫) 2 ρ := by simpa using cos_mem ρ 0 v
  have ht : MemLp (fun y => Real.sin ⟪y,v⟫) 2 ρ :=
    MemLp.of_bound (by fun_prop) 1 (.of_forall fun _ => by
      rw [Real.norm_eq_abs]
      exact Real.abs_sin_le_one _)
  have he (y : Affine.Space D) : Affine.score ν D b u γ y * Real.cos (a + ⟪y,v⟫) =
      Real.cos a * (Affine.score ν D b u γ y * Real.cos ⟪y,v⟫) -
      Real.sin a * (Affine.score ν D b u γ y * Real.sin ⟪y,v⟫) := by
    rw [Real.cos_add]
    ring
  simp only [mode,he]
  rw [integral_sub, integral_const_mul, integral_const_mul, Fourier.affine_sin, mul_zero, sub_zero]
  · exact (hs.integrable_mul hc).const_mul _
  exact (hs.integrable_mul ht).const_mul _

theorem mode_zero (h : IsMagneticCFTLimit ν z μ R Δ) {γ : ℝ} (hA : Silent Δ A γ)
    (hf : tsupport (f : Point 2 → ℝ) ⊆ {x | ‖x‖ < (M:ℝ)}) (a : ℝ) :
    Tendsto (fun s : ℕ => mode
      (reportLaw (Affine.prior ν (Affine.domain s M))
        (Affine.signal (Affine.domain s M) (Affine.strength ν s)))
      (Affine.score ν (Affine.domain s M) (Affine.strength ν s)
        (Affine.velocity A 0) (fun _ => γ)) a (Fourier.sample s M f)) atTop (𝓝 0) := by
  simpa only [phase,mul_zero] using (cosine_zero h hA hf).const_mul (Real.cos a)

end StressTensor.Primary.Rotation
end
