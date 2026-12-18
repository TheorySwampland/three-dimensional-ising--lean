module

public import StressTensor.Contact.Bridge
import Mathlib.Tactic.Abel

/-! The full and exterior shear comparisons agree whenever the same
calibrated cell realizes both cutoffs. -/

@[expose] public section
noncomputable section
namespace StressTensor.Contact.CoarseAgreement

open Filter QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Ward (Vanishes vanishes_iff grid physical ShearComparison)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {ℓ : ℝ × ℝ}
    {m : ℕ} {H : Point 2 → Tensor} {f : Fin m → RealTest} {ω R : ℝ}

theorem full (h : CoarseAgreement ν z ℓ ω) (hf : IsCompactFamily f) (hH : IsTensorTest H)
    (ht : ∀ x, (H x).trace = 0) :
    Vanishes (fun y a => smearedMoment ν z ℓ a H f - affineCut ν z (coarse ν ω y) H f 0 a) :=
  vanishes_iff.mpr (h.tensor hf hH ht)

theorem shear (h : CoarseAgreement ν z ℓ ω) (hf : IsCompactFamily f) (hH : IsTensorTest H)
    (ht : ∀ x, (H x).trace = 0)
    (hy : Vanishes (fun y a => grid ν z f R (physical H) y a -
      affineCut ν z (coarse ν ω y) H f 0 a)) :
    ShearComparison ν z R ω H f := by
  have he := (h.ward m f hf H hH ht).sub (h.full hf hH ht)
  refine (hy.add he).congr (.of_forall fun y => .of_forall fun a => ?_)
  abel

end StressTensor.Contact.CoarseAgreement
end
