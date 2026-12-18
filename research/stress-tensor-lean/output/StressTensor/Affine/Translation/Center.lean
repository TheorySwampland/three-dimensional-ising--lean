module

public import StressTensor.Affine.Translation.Raw
public import StressTensor.Affine.Translation.Subsequence

/-! Centering and the two finite averages preserve fixed-width
cancellation. The subsequence used to control the bare mean may be
different from the one for the magnetic pairing. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Translation

open Filter MeasureTheory QFTInfra.Foundation QFTInfra.WightmanAxiom QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open Contact (physicalBox)
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor}
    {μ : FieldLaw} {W : WightmanFamily 2} {Δ R h : ℝ} {m : ℕ} {f : Fin m → RealTest}
    {U : ℝ → Site → Ward.Variation}

theorem Small.grid (hc : IsMagneticCFTLimit ν z μ W Δ) (hR : 1 ≤ R)
    (hh : 0 < h) (hh' : h < 1)
    (h₀ : Small ν z (0 : Fin 0 → RealTest) R h U) (hf : Small ν z f R h U) :
    Tendsto (Ward.grid ν z f R U h) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨q,hq,hb⟩ := h₀
  obtain ⟨p,hp,hu⟩ := hf
  obtain ⟨P,_,hP⟩ := magnetic_mean hc hR hh hh' f
  have he : Tendsto (fun a => 2 * (p a + q a * P)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul,add_zero,mul_zero] using (hp.add (hq.mul_const P)).const_mul 2
  refine grid_limit hR hh hh' he ?_
  filter_upwards [hu,hb,hP] with a hav haz hm o j
  rw [reveal_pair]
  refine covariance_priority _ (fun A => maskedScore_l2 _ _ _ _ _ A _)
    (Ward.sample_l2 ν _ _ _) (fun A => ?_)
  rw [centered_pair]
  refine (abs_sub _ _).trans (add_le_add (hav o j A) ?_)
  rw [abs_mul]
  exact mul_le_mul (haz o j A) hm (abs_nonneg _) ((abs_nonneg _).trans (haz o j A))

theorem Along.grid (hc : IsMagneticCFTLimit ν z μ W Δ) (hR : 1 ≤ R)
    (hh : 0 < h) (hh' : h < 1)
    (h₀ : Along ν z (0 : Fin 0 → RealTest) R h U) (hf : Along ν z f R h U) :
    Tendsto (Ward.grid ν z f R U h) (𝓝[>] 0) (𝓝 0) :=
  Small.grid hc hR hh hh' h₀.small hf.small

end StressTensor.Affine.Translation
end
