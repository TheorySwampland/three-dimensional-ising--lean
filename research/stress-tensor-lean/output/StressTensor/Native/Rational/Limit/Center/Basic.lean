module

public import StressTensor.Local.Rotated.Mask
public import StressTensor.Local.Embedding.Center
public import StressTensor.Affine.Rotated.Fixed
public import StressTensor.Ward.Separation

/-! Exact identification of centered priority increments at a fixed
mesh. The same finite label type indexes both orientations. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.RotatedCenter

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D UniqueCFT.Radial
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Affine.Rotated (Frame Labels origin domain)
open UniqueCFT.Mixing (SpinLocal)
open UniqueCFT.Observation (averageIncrement)
open scoped Topology

variable (ν : CriticalState) (u : Point 2) (A : Tensor) (M s : ℕ)

def active (S : Finset (Labels M)) :=
  Affine.meanScore ν (Rotated.inner u M s) (Affine.strength ν s)
    (Affine.velocity (transform (householder u) A) 0) 0
    (Ward.mask _ (Rotated.mark u M S s))

theorem visible (S : Finset (Labels M)) :
    Affine.visible (Rotated.inner u M s) (Affine.Rotated.label (householder u) 0 s (2*M) M) S =
      Ward.mask _ (Rotated.mark u M S s) := by
  ext i
  simp only [Affine.visible, Ward.mask, Finset.mem_filter, Finset.mem_univ, true_and,
    Rotated.mark, Finset.mem_biUnion]
  constructor
  · intro hi
    exact ⟨_, hi, (Affine.Rotated.label_eq i _).mp rfl⟩
  · rintro ⟨j, hj, h⟩
    exact (Affine.Rotated.label_eq i j).mpr h ▸ hj

def centered (F : SpinConfiguration → ℝ) (σ : SpinConfiguration) :=
  F σ - ∫ τ, F τ ∂ν.val.toMeasure

theorem active_eq :
    Affine.uncentered ν (Rotated.inner u M s) (Affine.strength ν s)
      (Affine.velocity (transform (householder u) A) 0) 0
      (Affine.Rotated.label (householder u) 0 s (2*M) M) (origin M) =
    averageIncrement (active ν u A M s) (origin M) := by
  simp only [Affine.uncentered, visible]
  rfl

theorem active_local (S : Finset (Labels M)) :
    SpinLocal (Rotated.inner u M s) (active ν u A M s S) :=
  Affine.meanScore_local _ _ _ _ _ _

theorem active_average_local :
    SpinLocal (Rotated.inner u M s) (averageIncrement (active ν u A M s) (origin M)) := by
  rw [← active_eq]
  exact Affine.uncentered_local _ _ _ _ _ _ _

theorem oriented (F : Frame s) (hF : F.U = householder u) (hs : 0 < s) :
    F.anchored ν (domain (householder u) 0 s (2*M) M) 0 (transform (householder u) A) =
      centered ν (averageIncrement (active ν u A M s) (origin M)) := by
  have he := F.anchored_fixed hs (show 2*M ≤ 2*M from le_rfl) ν (transform (householder u) A)
  rw [hF] at he
  rw [he, ← active_eq]
  rfl

theorem standard (hs : 0 < s) :
    Affine.affineIncrement ν s (M:ℝ) A =
      centered ν (averageIncrement (Embedding.score ν A M s) (origin M)) := by
  rw [← Embedding.uncentered_eq ν A hs]
  rfl

end StressTensor.Local.RotatedCenter
end
