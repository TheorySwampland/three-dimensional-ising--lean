module

public import StressTensor.Cone.Strict
public import StressTensor.Color.Probe
public import StressTensor.Orbit.Products
public import StressTensor.RadialAnalytic.Probe
public import StressTensor.Shear.Main
import UniqueCFT.Limit.Equivalence
import UniqueCFT.Limit.TestChange

/-! Feed the magnetic witness into the cone. The unit magnetic state
is the one obtained from its exterior predictors. Its norm is positive,
and its reflection and dilation laws hold on the given tangent. -/

@[expose] public section
noncomputable section
namespace StressTensor.Cone

open UniqueCFT.Radial UniqueCFT.Transfer StressTensor.Shear StressTensor.Joint
open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Separation

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ η : FieldLaw}
    {Δ : ℝ} {z : ℝ → NormalizationFactor} {A : WightmanFamily 2}
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)

/-- The sole analytic input is separation of same-orbit pairs on the
matrix of two energy-three states and a scalar magnetic state. -/
theorem simple_of_independent (h : IsMagneticCFTLimit ν z η A Δ)
    (hsep : ∀ x y m : Space μ, Mode hcf.1 3 x → Mode hcf.1 3 y →
      Mode hcf.1 Δ m → (∀ v, reflect hμ v m = m) → m ≠ 0 →
      pairs (Element.matrix hμ hcf.1 x y m) (region 1) →
      separated (Element.matrix hμ hcf.1 x y m)) :
    Simple hμ hcf.1 := by
  obtain ⟨_,_,hl⟩ := UniqueCFT.exists_full_scaling_limit_of_weak h.1.1 h.2.1.nonzero p
  have hf : IsFullScalingLimit ν p μ := by
    rw [UniqueCFT.eq_of_full_scaling_limit (ν := ν) hl hμ]
    exact hl
  obtain ⟨V,hV⟩ := magnetic_family h hf hcf.1
  have hp := Element.magnetic_probes (Lower.Magnetic.of_tangent hμ hcf) h hf hV
  have hm := hp.mode hμ hcf
  obtain ⟨_,hK,_⟩ := hcf.2
  obtain ⟨_,_,⟨r⟩⟩ := exists_realization hμ
  obtain ⟨seed⟩ := Orbit.seed_exists
  exact simple_of_separation (hcf := hcf) (Orbit.loading h r hK seed) (Orbit.products r hK seed)
    (Shear.exclusion hμ hcf) hm (Color.reads_unit hμ hcf h hf hV) (fun x y hx hy =>
      hsep x y _ hx.2 hy.2 hm (hp.reflect hμ hcf) (hp.unit_ne_zero hμ hcf))

end StressTensor.Cone
end
