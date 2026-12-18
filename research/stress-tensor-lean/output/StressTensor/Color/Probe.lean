module

public import StressTensor.Color.Dominated
public import StressTensor.Color.Realization
import UniqueCFT.Analysis.Signed.Convergence
import Mathlib.Tactic.Linarith

/-! The unit magnetic state from actual cube predictors supplies the
single-leg identity, so all magnetic slots in the spherical matrix
element are represented in the same normalization. -/

@[expose] public section
noncomputable section
namespace StressTensor.Color

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Joint StressTensor.Shear StressTensor.Cone
open UniqueCFT.Radial
open UniqueCFT.Diamond.Domain.Magnetic.Plane (vector vector_ae)
open UniqueCFT.Signed (integral_product)
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ μ₀ : FieldLaw}
    {Δ : ℝ} {z : ℝ → NormalizationFactor} {R : WightmanFamily 2}
    {V : Point 2 → ℝ → Ambient μ} {x y : Space μ}
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)

/-- The single-leg integral identity outside the actual spherical shell.
The intermediate lattice predictor uses a cube a quarter as wide. -/
theorem reads_unit (h : IsMagneticCFTLimit ν z μ₀ R Δ) (hl : IsFullScalingLimit ν p μ)
    (hv : MagneticFamily ν p μ z V) :
    Reads (Element.point hμ hcf.1 (Element.unit V (probeScale μ₀ p)⁻¹)) := by
  intro ρ f hρ hf G hm hG
  let H := hm.toLp G
  have hH (x : Point 2) (hx : x ∈ tsupport ⇑f) : H ∈ localSpace μ (outsideAt x ρ) :=
    mem_lpMeas_iff_aestronglyMeasurable.mpr ((hG x hx).congr hm.coeFn_toLp.symm)
  have hH' (x : Point 2) (hx : x ∈ tsupport ⇑f) : H ∈ localSpace μ (exterior x (ρ/4)) := by
    refine localSpace_mono μ ?_ (hH x hx)
    intro w hw
    change ρ < radius (w-x) at hw
    change ρ/4 < dist w x
    rw [dist_eq_norm]
    linarith only [hρ, hw, radius_bound (w-x)]
  have he := (magnetic_integral hμ h hl hcf.1 hv (show 0 < ρ/4 by positivity) hf hH').2
  have hp := Element.magnetic_probes (Lower.Magnetic.of_tangent hμ hcf) h hl hv
  refine Eq.trans ?_ (he.trans ?_)
  · rw [← integral_product]
    apply integral_congr_ae
    filter_upwards [hm.coeFn_toLp, vector_ae hμ f] with ω hω hf'
    exact congrArg₂ (· * ·) hω.symm hf'.symm
  apply integral_congr_ae
  filter_upwards with w
  by_cases hw : f w = 0
  · rw [hw, zero_mul, zero_mul]
  apply congrArg (f w * ·)
  have hpair := hp.point_pair hμ hcf hρ (hH w (subset_tsupport _ hw))
  rw [real_inner_comm, ← real_inner_smul_left, ← hpair, real_inner_comm, ← integral_product]
  apply integral_congr_ae
  filter_upwards [hm.coeFn_toLp] with ω hω
  exact congrArg (· * _) hω

/-- For the canonical spherical magnetic state, cancellation of all
separated pairings rules out two nonzero lowest endpoint vectors. -/
theorem zero_of_unit (h : IsMagneticCFTLimit ν z μ₀ R Δ) (hl : IsFullScalingLimit ν p μ)
    (hv : MagneticFamily ν p μ z V) (hx : Lowest hμ hcf x) (hy : Lowest hμ hcf y)
    (he : Separation.separated
      (Element.matrix hμ hcf.1 x y (Element.unit V (probeScale μ₀ p)⁻¹))) :
    x = 0 ∨ y = 0 :=
  zero_of_matrix hx hy ((Element.magnetic_probes (Lower.Magnetic.of_tangent hμ hcf) h hl hv).mode
    hμ hcf) (reads_unit hμ hcf h hl hv) he

end StressTensor.Color
end
