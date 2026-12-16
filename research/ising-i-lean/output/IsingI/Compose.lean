module

public import QFTModel.Ising3D.QuantumFieldTheory.Definition
import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap

/-! Sequential continuity of test transformations on the strong dual. -/

@[expose] public section
noncomputable section
namespace IsingI

open Filter Topology QFTModel.Ising3D

/-- Precomposition by a fixed transformation of the test space. -/
theorem continuous_comp_right (L : RealTest →L[ℝ] RealTest) :
    Continuous (fun ω : TemperedField => ω.comp L) :=
  (ContinuousLinearMap.precomp ℝ L).continuous

/-- A convergent sequence of transformations sends a bounded set of tests
into a common bounded set. Strong convergence of the fields is uniform on
this larger set, so both arguments can vary along the sequence. -/
theorem tendsto_comp_field {ω : ℕ → TemperedField} {φ : TemperedField}
    {L : ℕ → RealTest →L[ℝ] RealTest} (hω : Tendsto ω atTop (𝓝 φ))
    (hL : Tendsto L atTop (𝓝 (ContinuousLinearMap.id ℝ RealTest))) :
    Tendsto (fun j => (ω j).comp (L j)) atTop (𝓝 φ) := by
  have hsub : Tendsto (fun j => ω j - φ) atTop (𝓝 0) := by
    simpa only [sub_self] using hω.sub_const φ
  have hleft : Tendsto (fun j => (ω j - φ).comp (L j)) atTop (𝓝 0) := by
    refine ContinuousLinearMap.hasBasis_nhds_zero.tendsto_right_iff.mpr ?_
    rintro ⟨S, V⟩ ⟨hS, hV⟩
    have hb := ContinuousLinearMap.isVonNBounded_image2_apply (hL.isVonNBounded_range ℝ) hS
    filter_upwards [hsub.eventually (ContinuousLinearMap.eventually_nhds_zero_mapsTo hb hV)]
      with j hj
    intro x hx
    exact hj ⟨L j, ⟨j, rfl⟩, x, hx, rfl⟩
  have hright : Tendsto (fun j => φ.comp (L j)) atTop (𝓝 φ) :=
    ((ContinuousLinearMap.postcomp RealTest φ).continuous.tendsto _).comp hL
  simpa only [ContinuousLinearMap.sub_comp, sub_add_cancel, zero_add] using hleft.add hright

end IsingI
end
