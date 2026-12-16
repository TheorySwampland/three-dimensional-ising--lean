module

public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! A finite family of finite-dimensional input slots suffices for
continuity. The output need not be finite-dimensional. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

open scoped Classical

variable {ι Z : Type*} {V : ι → Type*} [Fintype ι]
    [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    [∀ i, FiniteDimensional ℝ (V i)] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem many_continuous (P : (Π i, V i) →ₘₗ[ℝ] Z) : Continuous P := by
  let I := fun i => Fin (Module.finrank ℝ (V i))
  let b (i) := Module.finBasis ℝ (V i)
  let c (i) (j : I i) := ((b i).coord j).toContinuousLinearMap
  have he (v : ∀ i, V i) : P v = ∑ r : ∀ i, I i,
      (∏ i, c i (r i) (v i)) • P (fun i => b i (r i)) := by
    have hv : v = (fun i => ∑ j : I i, c i j (v i) • b i j) :=
      funext fun i => ((b i).sum_repr _).symm
    conv_lhs => rw [hv]
    rw [P.map_sum]
    exact Finset.sum_congr rfl fun r _ => P.map_smul_univ _ _
  rw [show (P : (∀ i, V i) → Z) = _ from funext he]
  exact continuous_finsetSum _ fun r _ => (continuous_finsetProd _ fun i _ =>
    (c i (r i)).continuous.comp (continuous_apply i)).smul continuous_const

def asContinuous (P : (Π i, V i) →ₘₗ[ℝ] Z) : ContinuousMultilinearMap ℝ V Z :=
  ⟨P,many_continuous P⟩

end UniqueCFT.Rigidity.Profile
end
