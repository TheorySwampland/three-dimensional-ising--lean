module

public import StressTensor.Local.RotatedWindow.Transfer
public import StressTensor.Native.Fourier.Symmetry
import StressTensor.Shear.Cube
import UniqueCFT.Analysis.HarmonicProfile
import Mathlib.Tactic.Linarith

/-! Both exterior supports lie in a fixed physical annulus about their respective moving centers. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.RotatedWindow

open Filter MeasureTheory QFTInfra.Foundation UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)
open StressTensor.Native.Cut
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {W : WightmanFamily 2} {Δ : ℝ}

open Native.Fourier (UnitTest reflected)

variable {M : ℕ} {d : Stage} {y : Point 2}

theorem cutoff_pos (hM : d.M = (M:ℝ)) : 0 < M := by
  have hp := d.cutoff
  rw [hM] at hp
  exact Nat.cast_pos (α := ℝ) |>.mp (by linarith)

theorem annulus (hM : d.M = (M:ℝ)) (f : UnitTest) {v : Point 2}
    (hv : v ∈ tsupport ⇑f.val) (hy : radius y ≤ 1 / 16) :
    d.δ * ((2*M : ℕ):ℝ) < ‖v-y‖ := by
  have hv' : 1 < radius v := f.property.2 hv
  have hm := d.margin
  rw [hM] at hm
  push_cast
  linarith only [hm, hv', hy, Shear.radius_bound v, UniqueCFT.norm_le_euclidean_radius y,
    norm_le_norm_sub_add v y]

theorem paired_support (hM : d.M = (M:ℝ)) (u : Point 2) (f : UnitTest)
    (hy : y ∈ tsupport ⇑(Bump.φ 1)) :
    ∃ L : ℕ, 2*M < L ∧
      tsupport ⇑f.val ⊆ {v | d.δ * ((2*M:ℕ):ℝ) < ‖v-y‖ ∧ ‖v-y‖ < d.δ*L} ∧
      tsupport ⇑((mirror u).pull f.val) ⊆ {v |
        d.δ * ((2*M:ℕ):ℝ) < ‖v-(householder u).mulVec y‖ ∧
        ‖v-(householder u).mulVec y‖ < d.δ*L} := by
  have hy' := Bump.phi_radius y hy
  have hu : radius ((householder u).mulVec y) ≤ 1/16 := by
    rwa [← mirror_motion, mirror_radius]
  obtain ⟨B,hB⟩ := f.property.1.isCompact.isBounded.exists_norm_le
  obtain ⟨C,hC⟩ := (reflected u f).property.1.isCompact.isBounded.exists_norm_le
  obtain ⟨L,hL⟩ := exists_nat_gt (max ((2*M:ℕ):ℝ) ((max B C + 1) / d.δ))
  obtain ⟨hs,hl⟩ := max_lt_iff.mp hL
  rw [div_lt_iff₀ d.positive,mul_comm (L:ℝ)] at hl
  refine ⟨L,Nat.cast_lt.mp hs,fun v hv => ⟨annulus hM f hv hy', ?_⟩,
    fun v hv => ⟨annulus hM (reflected u f) hv hu, ?_⟩⟩
  · linarith only [hl, hB v hv, le_max_left B C, norm_sub_le v y,
      UniqueCFT.norm_le_euclidean_radius y, hy']
  linarith only [hl, hC v hv, le_max_right B C, norm_sub_le v ((householder u).mulVec y),
    UniqueCFT.norm_le_euclidean_radius ((householder u).mulVec y), hu]

end StressTensor.Local.RotatedWindow
end
