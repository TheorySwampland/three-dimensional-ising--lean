module

public import StressTensor.Local.Rotated.Mask
public import StressTensor.Local.RotatedMode.Geometry
public import StressTensor.Local.Support.Fixed

/-! The reflected test vanishes on every site of the padded box
outside the active cube. Its lifted vector converges to the original
test in the common physical Hilbert space. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Rotated

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open UniqueCFT.Radial
open Affine.Rotated (coord mem_domain)
open Grid (Box siteLift)
open scoped Topology

variable (u : Point 2) {s M : ℕ} {φ : RealTest}

theorem embed_sample (hs : 0 < s)
    (hφ : tsupport (φ : Point 2 → ℝ) ⊆ {x | ‖x‖ < (M:ℝ)}) :
    embed (inner_subset u s M) (Support.sample s (inner u M s) ((mirror u).pull φ)) =
      Fourier.sample s (2*M) ((mirror u).pull φ) := by
  ext i
  rw [embed_apply, extension, Fourier.sample_apply]
  split
  · rfl
  next hi =>
    have hz : ((mirror u).pull φ) (latticePoint (s:ℝ)⁻¹ i.val) = 0 := by
      rw [(mirror u).pull_apply]
      by_contra he
      apply hi
      refine mem_domain.mpr ⟨i.property, ?_⟩
      rw [coord_mirror, Grid.mesh_eq s hs]
      exact (hφ (subset_tsupport _ he)).le
    rw [hz, mul_zero]

def sensor (u : Point 2) (M s : ℕ) : Affine.Space (inner u M s) →ₗᵢ[ℝ] Grid.Physical :=
  (Grid.Rigid.turn (householder_orthogonal u) 0).comp
    ((siteLift s (2*M)).comp (embed (inner_subset u s M)))

theorem lift_sample (hφ : tsupport (φ : Point 2 → ℝ) ⊆ {x | ‖x‖ < (M:ℝ)}) :
    Tendsto (fun s => sensor u M s (Support.sample s (inner u M s) ((mirror u).pull φ)))
      atTop (𝓝 (φ.toLp 2 volume)) := by
  have h := ((Grid.Rigid.turn (householder_orthogonal u) 0).continuous.tendsto _).comp
    (Fourier.lift_tendsto (RotatedMode.pulled_support u hφ))
  rw [RotatedMode.turn_pull] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with s hs
  exact congrArg (fun v => Grid.Rigid.turn (householder_orthogonal u) 0 (siteLift s (2*M) v))
    (embed_sample u hs hφ).symm

end StressTensor.Local.Rotated
end
