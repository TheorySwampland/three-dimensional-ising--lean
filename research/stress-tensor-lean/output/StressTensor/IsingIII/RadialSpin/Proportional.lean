module

public import StressTensor.Probe.Law
public import UniqueCFT.Conformal.Radial.MirrorPrimary
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition.Separated
import StressTensor.Cone.Main
import StressTensor.Native.Frame
import StressTensor.Primary.Frame.Unique
import StressTensor.Shear.Line

/-! A symmetric traceless tensor multiplet is determined by its 01 entry.
On the variance law of the given magnetic witness the degree-three entries
lie on a single line, independently of the probe and the vanishing mesh. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin

open UniqueCFT.Radial QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ η : FieldLaw}
    {Δ : ℝ} {z : ℝ → NormalizationFactor} {R : WightmanFamily 2}

/-- The ordinary tensor action under every reflection, spin-flip parity
and radial energy on the magnetic sphere. The polarization is arbitrary. -/
structure Multiplet (hμ : IsSubsequentialScalingLimit ν p a μ) (hs : IsScaleCovariant μ Δ)
    (W : Tensor →ₗ[ℝ] Space μ) : Prop where
  symmetric : ∀ A, W A.transpose = W A
  traceless : W 1 = 0
  even : ∀ A, UniqueCFT.Radial.Even hμ (W A)
  mirror : ∀ (w : Point 2) A, W (transform (householder w) A) = reflect hμ w (W A)
  mode : ∀ A, Mode hs 3 (W A)

namespace Multiplet

variable {hμ : IsSubsequentialScalingLimit ν p a μ} {hs : IsScaleCovariant μ Δ}
    {W U : Tensor →ₗ[ℝ] Space μ}

theorem smul (hW : Multiplet hμ hs W) (c : ℝ) : Multiplet hμ hs (c • W) where
  symmetric A := by rw [LinearMap.smul_apply, LinearMap.smul_apply, hW.symmetric]
  traceless := by rw [LinearMap.smul_apply, hW.traceless, smul_zero]
  even A := by
    rw [UniqueCFT.Radial.Even, LinearMap.smul_apply, map_smul, show spin hμ (W A) = W A from
      hW.even A]
  mirror w A := by rw [LinearMap.smul_apply, LinearMap.smul_apply, hW.mirror, map_smul]
  mode A := Shear.mode_smul (hW.mode A) c

private theorem sector (hW : Multiplet hμ hs W) : Shear.Sector hμ (W Native.face) := by
  refine ⟨hW.even _, ?_, ?_, ?_, ?_⟩
  · rw [← hW.mirror, Native.axis_transform, ite_eq_right (by decide), map_neg]
  · rw [← hW.mirror, Native.axis_transform, ite_eq_right (by decide), map_neg]
  · rw [← hW.mirror, Native.axis_transform, ite_eq_left rfl]
  · rw [← hW.mirror, Native.face_swap, hW.symmetric]

/-- The trace term left by reflection covariance vanishes for both maps. -/
theorem ext (hU : Multiplet hμ hs U) (hW : Multiplet hμ hs W)
    (he : U (Matrix.single 0 1 1) = W (Matrix.single 0 1 1)) : U = W := by
  apply sub_eq_zero.mp
  apply LinearMap.ext
  intro A
  have hi := Primary.Frame.one_component hμ (U - W)
    (fun w B => by rw [LinearMap.sub_apply, LinearMap.sub_apply, hU.mirror, hW.mirror, map_sub])
    (fun B => by rw [LinearMap.sub_apply, LinearMap.sub_apply, hU.symmetric, hW.symmetric])
    (sub_eq_zero.mpr he) A
  rw [hi, LinearMap.sub_apply, hU.traceless, hW.traceless, sub_zero, smul_zero,
    LinearMap.zero_apply]

theorem face_ne_zero (hW : Multiplet hμ hs W) (hn : W ≠ 0) :
    W (Matrix.single 0 1 1) ≠ 0 := by
  intro he
  apply hn
  have h0 : Multiplet hμ hs 0 := zero_smul ℝ W ▸ hW.smul 0
  exact hW.ext h0 he

end Multiplet

/-- Any nonzero multiplet generates every multiplet on the same sphere,
including the zero map. The scalar is unique even for that map. -/
theorem proportional (h : IsMagneticCFTLimit ν z η R Δ) (p : NormalizationTest)
    (ha : IsVanishingMesh a) {W U : Tensor →ₗ[ℝ] Space (Probe.law η p)}
    (hW : Multiplet ((Probe.full h p).isSubsequentialScalingLimit ha) (Probe.scale h p) W)
    (hn : W ≠ 0)
    (hU : Multiplet ((Probe.full h p).isSubsequentialScalingLimit ha) (Probe.scale h p) U) :
    ∃! c : ℝ, U = c • W := by
  have hx : W Native.face ≠ 0 := hW.face_ne_zero hn
  let c : ℝ := ⟪W Native.face, U Native.face⟫ / ⟪W Native.face, W Native.face⟫
  have he : U Native.face = c • W Native.face := by
    apply sub_eq_zero.mp
    refine Cone.simple_on_probe h p ha _ _ hW.sector (hW.mode _)
      (hU.sector.sub (hW.sector.smul c))
      (Shear.mode_sub (hU.mode _) (Shear.mode_smul (hW.mode _) c)) ?_ hx
    rw [inner_sub_right, real_inner_smul_right (W Native.face) (W Native.face) c,
      show c = _ from rfl, div_mul_cancel₀ _ (inner_self_ne_zero.mpr hx),
      sub_self]
  have hu : U = c • W := hU.ext (hW.smul c) he
  exact ⟨c, hu, fun _ he' => smul_left_injective ℝ (m := W) hn (he'.symm.trans hu)⟩

end StressTensor.IsingIII.RadialSpin
end
