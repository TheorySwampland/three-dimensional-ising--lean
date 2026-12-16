module

public import UniqueCFT.Lattice.Report.Arc.Far.Beyond
public import Mathlib.Analysis.Normed.Operator.Bilinear

/-! Coordinatewise margins imply a common operator norm estimate.
Only the coordinates of a single pair of real bases are needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Far.Beyond

open QFTModel.Ising3D
open scoped Classical

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {d : ℝ}

theorem vector [FiniteDimensional ℝ E] {f : Site → E}
    (h : ∀ l : E →ₗ[ℝ] ℝ, Beyond d (fun z => l (f z))) : Beyond d f := by
  let b := Module.finBasis ℝ E
  have he (z : Site) : f z = ∑ i, (b.coord i (f z)) • b i := (b.sum_repr _).symm
  have ht : f = (fun z => ∑ i, (b.coord i (f z)) • b i) := funext he
  rw [ht]
  apply sum (f := fun i z => b.coord i (f z) • b i)
  intro i _
  exact (h (b.coord i)).control (norm_nonneg (b i))
    fun z => by rw [norm_smul,mul_comm]

theorem operator [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {f : Site → E →L[ℝ] F}
    (h : ∀ x : E, ∀ l : F →ₗ[ℝ] ℝ, Beyond d (fun z => l (f z x))) : Beyond d f := by
  let b := Module.finBasis ℝ E
  let c := fun i => (b.coord i).toContinuousLinearMap
  have he : f = fun z => ∑ i, (c i).smulRight (f z (b i)) := by
    funext z
    apply ContinuousLinearMap.ext
    intro x
    have hn := congrArg (f z) (b.sum_repr x).symm
    rw [map_sum] at hn
    rw [_root_.sum_apply]
    exact hn.trans (Finset.sum_congr rfl fun i _ => by rw [map_smul]; rfl)
  rw [he]
  apply sum (f := fun i z => (c i).smulRight (f z (b i)))
  intro i _
  exact (vector (f := fun z => f z (b i)) (h _)).control (norm_nonneg (c i))
    fun z => (ContinuousLinearMap.norm_smulRight_apply _ _).le

end UniqueCFT.Report.Arc.Far.Beyond
end
