module

public import UniqueCFT.Model.WindowScale
public import UniqueCFT.Model.Reading
public import UniqueCFT.Entropy.Contact.Transfer
public import UniqueCFT.Entropy.Contact.ScaledLaw
import Mathlib.Tactic.FieldSimp

/-! A saturated dilation-fixed limit has the selected strip reading
as its unit-disk slope. The exceptional set of radii may contain the
unit radius, so the comparison is first made at a good radius. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS

open Entropy Entropy.Pulse Entropy.Sweep Planar PulseWord.Algebra Spectrum
open Coupling (globalGerm)
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {a : ℕ → ℝ} {R : WightmanFamily 2} {Δ : ℝ}
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hR : IsWightmanReconstruction μ R)

private theorem open_band (x y L : ℝ) : IsOpen (band x y L) :=
  (isOpen_lt continuous_const Complex.continuous_im).inter
    ((isOpen_lt Complex.continuous_im continuous_const).inter
      ((isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)))

theorem reconstructed_reading :
    StripWindow.reading (GNS.vacuum R) (planeNet (completedGround hμ hR).net) =
      StripWindow.physicalReading μ := by
  let D := canonical (ν := ν) hμ
  let e := Wick.orientedPlane hμ hR
  have he : e (Planar.vacuum globalGerm μ.toMeasure) = GNS.vacuum R :=
    Wick.orientedPlane_vacuum hμ hR
  rw [reconstructed_plane,physicalPlane_eq hμ hR D,StripWindow.physicalReading_eq (ν := ν) hμ D]
  funext d L g
  rw [StripWindow.reading,StripWindow.reading,Function.comp_apply,Function.comp_apply,
    D.openNet_eq (open_band _ _ _),D.openNet_eq (open_band _ _ _),← he]
  exact mutualInfo_represent e (norm_vacuum _ _) _ _

theorem reconstructed_strip :
    bandRate (GNS.vacuum R) (completedGround hμ hR).net = physicalStrip μ := by
  funext w
  rw [bandRate,reconstructed_reading,physicalStrip]

theorem reconstructed_slope (hs : IsScaleCovariant μ Δ)
    (hsat : NetSaturation (GNS.vacuum R) (planeNet (completedGround hμ hR).net)
      (bandRate (GNS.vacuum R) (completedGround hμ hR).net)) :
    armSlope (netContact (GNS.vacuum R) (planeNet (completedGround hμ hR).net) 1) =
      physicalStrip μ 1 / 2 := by
  rw [reconstructed_strip] at hsat
  obtain ⟨s,_,hl,he,_⟩ := (Selection.ae_exp_iff.mpr hsat).exists
  have hr := Real.exp_pos s
  have ht := (reconstructed_scale hμ hR hs _ hr).slope_of_law
    (vacuum_information R).unit hr (r := 1) (g := physicalStrip μ (2 * Real.exp s))
    (by rwa [mul_one])
  rw [mul_one,he,(physical_strip ν p).fixed hμ hs (mul_pos two_pos hr)] at ht
  rw [← ht]
  field_simp

end UniqueCFT.GNS
end
