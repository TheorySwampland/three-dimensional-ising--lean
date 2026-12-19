module

public import StressTensor.IsingIII.RadialSpin.Odd.Basic
public import StressTensor.IsingIII.RadialSpin.Odd.Density.Product

/-! A common translation sends every point of a finite magnetic
product to its translate without changing its radius or amplitude. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Intrinsic

open Filter MeasureTheory UniqueCFT.Radial UniqueCFT.Coupling QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open StressTensor.IsingIII.RadialSpin.Odd Odd.Density

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ) (hs : IsScaleCovariant μ Δ)
    {n : ℕ} {u : Space μ}

theorem shift_insert (d : ℝ) (x : Space μ) (v y : Point 2) (s : ℝ) :
    shiftLp hμ v (insertAt hμ hs d x y s) = insertAt hμ hs d x (v+y) s := by
  rw [insertAt, insertAt, place_apply, place_apply, map_smul, shiftLp_add]

theorem shift_magneticProduct (hu : Mode hs Δ u) (v : Point 2) (Y : Config 2 n) (s : ℝ) :
    shiftLp hμ v (magneticProduct hμ hs u hu Y s) =
      magneticProduct hμ hs u hu (fun i => v + Y i) s := by
  have hi : ∀ᵐ ω ∂μ.toMeasure, ∀ i,
      insertAt hμ hs Δ u (Y i) s (shift v ω) = insertAt hμ hs Δ u (v + Y i) s ω := by
    refine ae_all_iff.mpr fun i => ?_
    refine (shift_ae hμ v (insertAt hμ hs Δ u (Y i) s)).symm.trans ?_
    rw [shift_insert]
  apply Lp.ext
  refine ((shift_ae hμ v _).trans ((shift_preserving hμ v).quasiMeasurePreserving.ae_eq_comp
    (magneticProduct_ae hμ hs hu Y s))).trans ?_
  refine EventuallyEq.trans ?_ (magneticProduct_ae hμ hs hu (fun i => v + Y i) s).symm
  filter_upwards [hi] with ω hω
  exact Finset.prod_congr rfl fun i _ => hω i

end StressTensor.IsingIII.RadialSpin.Intrinsic
end
