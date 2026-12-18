module

public import StressTensor.Lower.Units
import UniqueCFT.Analysis.HarmonicProfile

/-! A fixed exterior common to every strain point in a compact window.
The magnetic supports are not required to be disjoint from each other. -/

@[expose] public section
noncomputable section
namespace StressTensor.Lower

open QFTInfra.Foundation UniqueCFT.Radial UniqueCFT.Coupling
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

def Clear (H : Point 2 → Tensor) (f : Fin 2 → RealTest) (ρ : ℝ) : Prop :=
  ∀ x ∈ tsupport H, ∀ i, ∀ y ∈ tsupport (f i : Point 2 → ℝ), ρ < ‖y - x‖

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ ρ : ℝ} {H : Point 2 → Tensor} {f : Fin 2 → RealTest} {x : Point 2}

theorem Clear.cube (hc : Clear H f ρ) (hm : Magnetic μ Δ) (hf : IsCompactFamily f)
    (hx : x ∈ tsupport H) :
    hm.vector (f 0) (f 1) ∈ KernelScale.space μ {y | ρ < dist y x} := by
  have he (i : Fin 2) : tsupport ⇑(f i) ⊆ {y | ρ < dist y x} := by
    intro y hy
    simpa only [Set.mem_ofPred_eq,dist_eq_norm] using hc x hx i y hy
  exact hm.vector_local (hf 0) (hf 1) (he 0) (he 1)

theorem Clear.outside (hc : Clear H f ρ) (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hm : Magnetic μ Δ) (hf : IsCompactFamily f) (hx : x ∈ tsupport H) :
    shiftLp hμ (-x) (hm.vector (f 0) (f 1)) ∈ localSpace μ (outside ρ) := by
  have hh : hm.vector (f 0) (f 1) ∈ localSpace μ {y | ρ < dist y x} := hc.cube hm hf hx
  refine localSpace_mono μ ?_ (shiftLp_local hμ (-x) hh)
  rintro _ ⟨y,hy,rfl⟩
  change ρ < dist y x at hy
  rw [dist_eq_norm] at hy
  exact hy.trans_le (UniqueCFT.norm_le_euclidean_radius (y-x))

end StressTensor.Lower
end
