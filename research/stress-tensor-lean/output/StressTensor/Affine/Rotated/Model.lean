module

public import StressTensor.Affine.Rotated.Include
public import StressTensor.Affine.Rotated.Full
public import StressTensor.Affine.Exchange.Frame

/-! The rotated mesh satisfies the common finite-experiment interface.
The labels and the distinguished origins are definitionally unchanged. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Rotated.Frame

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Sharp (amplitude)

variable {s : ℕ} (f : Frame s) (hs : 0 < s)

def model : Exchange.Frame s where
  Label := f.Label
  finite _ _ := inferInstance
  eq _ _ := inferInstance
  label := f.label
  origin := f.origin
  radius _ x i h := (f.origin_radius hs x i h).trans (by omega)
  embed h x := f.labelEmbedding h x
  embed_origin _ _ := rfl
  embed_label _ _ _ := rfl

theorem model_coupled (ν : CriticalState) (D : Finset Site) (x y : Site) :
    Exchange.coupled ν .grid s (f.model hs) (Exchange.axes hs le_rfl) D x y =
      f.cross ν D (amplitude ν s) x y := rfl

theorem model_row (ν : CriticalState) (A : Tensor) :
    (f.model hs).row ν .grid s (Exchange.axes hs le_rfl) A =
      fun D => f.row ν D (amplitude ν s) A := rfl

end StressTensor.Affine.Rotated.Frame
end
