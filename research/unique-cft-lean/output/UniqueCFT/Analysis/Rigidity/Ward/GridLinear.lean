module

public import UniqueCFT.Analysis.Rigidity.Ward.GridPart
public import UniqueCFT.Analysis.Rigidity.Ward.Offset
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Test an identity of finite-ring coefficients in arbitrary real
coordinates. Each test may require different truncation parameters.
The finite part of the vector sequence is taken before testing. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward

open Profile (Grid Point site)
open Filter
open scoped Topology

variable {ι V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {b : ℕ} {U : Set (Point ι)} {u : Point ι → ℕ → V} {f : Point ι → V}

theorem GridValue.coordinates
    (h : ∀ L : V →ₗ[ℝ] ℝ, GridValue b U (fun x n => L (u x n)) (fun x => L (f x))) :
    GridValue b U u f := by
  intro n z hz l hl v ht
  rw [← sub_eq_zero,← Module.forall_dual_apply_eq_zero_iff ℝ]
  intro L
  rw [map_sub,sub_eq_zero]
  have he := (L.toContinuousLinearMap.continuous.tendsto _).comp ht
  rw [← average_map] at he
  exact h L n z hz l hl _ he

def gapLevel (d k : ℕ) := k - k/(d+1)

theorem gapLevel_grows {d : ℕ} (hd : 0 < d) : Tendsto (gapLevel d) atTop atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [eventually_ge_atTop (2*b)] with k hk
  have hi : k/(d+1) ≤ k/2 := Nat.div_le_div_left (by omega) (by decide : 0 < (2:ℕ))
  unfold gapLevel
  omega

theorem offset_gap (d k i j : ℕ) : k+i+j - (k/(d+1)+i) = gapLevel d k + j := by
  have h := Nat.div_le_self k (d+1)
  unfold gapLevel
  omega

end UniqueCFT.Rigidity.Ward
end
