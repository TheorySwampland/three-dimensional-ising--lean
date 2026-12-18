module

public import StressTensor.Probe.Detection.Basic
public import StressTensor.Shear.Detect.Native
public import StressTensor.Native.Reading
import Mathlib.Tactic.Linarith

/-! The shear read by the separated Ward experiment is the face test.
Reflecting both magnetic windows in the tilted plane detects the bond
difference with exactly twice the same nonzero pairing. -/

@[expose] public section
noncomputable section
namespace StressTensor.Probe

open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Radial StressTensor.Shear
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {Δ : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    {f g : RealTest}

private theorem exterior_reflect (y : Point 2) (he : Lower.Exterior 1 f g) :
    Lower.Exterior 1 ((mirror y).pull f) ((mirror y).pull g) := by
  refine ⟨(mirror y).pull_compact he.compact_f, (mirror y).pull_compact he.compact_g,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [UniqueCFT.Coupling.Rigid.pull_apply]
    exact he.nonneg_f _
  · intro x
    rw [UniqueCFT.Coupling.Rigid.pull_apply]
    exact he.nonneg_g _
  · rw [Lower.pull_support]
    intro x hx
    have h : 1 < radius ((mirror y).motion x) := he.outside_f hx
    rwa [mirror_radius] at h
  · rw [Lower.pull_support]
    intro x hx
    have h : 1 < radius ((mirror y).motion x) := he.outside_g hx
    rwa [mirror_radius] at h
  rw [Lower.pull_support, Lower.pull_support, Set.disjoint_left]
  exact fun _ hx hy => Set.disjoint_left.mp he.disjoint hx hy

theorem exterior_norm {x : Point 2} (hx : x ∈ outside 1) : 1 / 2 < ‖x‖ := by
  linarith only [show 1 < radius x from hx, radius_bound x]

variable (hcf : IsConformalField μ Δ) (P : Native.Response hμ hcf.1)
    (V : Point 2 → ℝ → Ambient μ) (hm : Lower.Magnetic μ Δ)

private theorem stress_at_origin (he : Lower.Exterior 1 f g) (A : Tensor) :
    ⟪(P.data V).stress 0 (1/4) A, hm.vector f g⟫ =
      ⟪profile hcf.1 (P.W A) (1/2), hm.vector f g⟫ := by
  have hx : hm.vector f g ∈ localSpace μ (outsideAt 0 (1/2)) := by
    rw [outsideAt_zero]
    exact localSpace_mono μ (fun _ h => lt_trans (by norm_num : (1:ℝ)/2 < 1) h) (he.local hm)
  rw [show (1:ℝ)/4 = (1/2)/2 by norm_num, Detect.native_outer hcf P V
    (show 0 < (1:ℝ)/2 by norm_num) 0 A hx, shiftLp_zero]

theorem point_detector (hr : Lower.Reads (P.data V).stress) (j : Unit.Channel) :
    ∃ f g : RealTest, Lower.Exterior 1 f g ∧
      ⟪(P.data V).stress 0 (1/4) j.polarization, hm.vector f g⟫ ≠ 0 := by
  obtain ⟨f, g, he, hn⟩ := Lower.detect_vector hm (Detect.native_linear hcf P V)
    (Detect.native_orbit hcf P V hm) hr (show 0 < (1:ℝ)/2 by norm_num)
  norm_num at he
  cases j with
  | face =>
    refine ⟨f,g,he,?_⟩
    change ⟪(P.data V).stress 0 (1/4) Lower.cross, hm.vector f g⟫ ≠ 0
    rw [stress_at_origin hcf P V hm he, Detect.native_cross hcf P]
    exact hn
  | bond =>
    have he' := exterior_reflect tilt he
    refine ⟨_,_,he',?_⟩
    change ⟪(P.data V).stress 0 (1/4) Native.axial,
      hm.vector ((mirror tilt).pull f) ((mirror tilt).pull g)⟫ ≠ 0
    have hv : profile hcf.1 (reflect hμ tilt (P.W Native.face)) (1/2) =
        reflectLp hμ tilt (profile hcf.1 (P.W Native.face) (1/2)) := by
      rw [profile, profile, map_smul, reflectLp_move, reflect_val]
    rw [stress_at_origin hcf P V hm he', P.W_axial, Native.profile_smul, hv,
      ← Fusion.vector_reflect hμ hm, real_inner_smul_left, LinearIsometry.inner_map_map]
    exact mul_ne_zero two_ne_zero hn

end StressTensor.Probe
end
