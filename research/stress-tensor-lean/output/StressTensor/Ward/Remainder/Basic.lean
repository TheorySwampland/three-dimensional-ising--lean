module

public import StressTensor.Ward.Removal
public import StressTensor.Ward.Offset
public import StressTensor.Ward.Estimate

/-! Centered readings on a common space of spins and two copies of
the original detector noise. Truncating an observation uses exactly
the same spin and noise sample as the full observation. -/

@[expose] public section
noncomputable section
namespace StressTensor.Ward.Remainder

open MeasureTheory Filter QFTModel.Ising3D
open UniqueCFT.Observation (L2Bound)
open Contact (physicalBox coarseSide coarseCutoff)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (translate)
open scoped Topology

variable {D E : Finset Site} (ν : CriticalState)

def reading (h : E ⊆ D) (s : ℕ) (o : Site) (U : Variation)
    (x : SpinConfiguration × Noise D) :=
  fluctuation ν E (Affine.strength ν s) U.1 U.2 (Affine.label E s o)
    (Affine.origin E s o) x.1 (restrictNoise h x.2)

def window (D : Finset Site) (s : ℕ) (M : ℝ) (o : Site) :=
  D ∩ translate o (Affine.domain s M)

theorem window_subset (D : Finset Site) (s : ℕ) (M : ℝ) (o : Site) :
    window D s M o ⊆ D := Finset.inter_subset_left

def Tail (R ω : ℝ) (U : ℝ → Site → Variation) : Prop :=
  ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ᶠ a in 𝓝[>] (0:ℝ),
    let D := physicalBox R a
    let s := coarseSide h a⁻¹
    let M := coarseCutoff ω h
    ∀ o ∈ physicalBox (2*R) a, L2Bound (ν.val.toMeasure.prod (noise D))
      (fun x => reading ν (Finset.Subset.refl D) s o (U a o) x -
        reading ν (window_subset D s M o) s o (U a o) x) (h^4)

end StressTensor.Ward.Remainder
end
