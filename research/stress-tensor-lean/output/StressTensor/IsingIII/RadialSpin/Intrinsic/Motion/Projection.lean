module

public import UniqueCFT.Conformal.Radial.Semigroup
public import StressTensor.Shear.Projection

/-! Project an exterior observable after moving its support outwards.
Moving the test inwards allows the spherical separation identity to
be applied before compressing the radial evolution. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Intrinsic

open UniqueCFT.Radial QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ t : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)

include hμ in
theorem project_outward (hcf : IsConformalField μ Δ) (ht : 0 ≤ t)
    {F : Ambient μ} (hF : F ∈ localSpace μ (outside 1)) :
    (sphere μ).orthogonalProjectionOnto (move hcf.1 (-t) F) =
      S hcf.1 t ((sphere μ).orthogonalProjectionOnto F) := by
  apply ext_inner_left ℝ
  intro x
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, ← move_inner,
    ← S_symmetric hμ hcf, S_apply]
  exact separation hμ hcf _ (inward hcf.1 ht (below_inside μ x.property)) F hF

theorem project_reflect (hs : IsScaleCovariant μ Δ) (v : Point 2) (F : Ambient μ) :
    (sphere μ).orthogonalProjectionOnto (reflectLp hμ v F) =
      reflect hμ v ((sphere μ).orthogonalProjectionOnto F) := by
  simpa only [shell_apply, Real.log_one, move_zero] using
    (Shear.shell_reflect hμ hs 1 v F).symm

end StressTensor.IsingIII.RadialSpin.Intrinsic
end
