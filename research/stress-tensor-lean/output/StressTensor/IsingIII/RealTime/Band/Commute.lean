module

public import StressTensor.IsingIII.RealTime.Band.Lift
public import StressTensor.IsingIII.RealTime.Band.Resolution
public import UniqueCFT.Conformal.Domain.Frame
public import UniqueCFT.Conformal.Spectrum.Smoothing

/-! The spectral projections reduce every bounded operator commuting with
time translation. In particular the band inverse commutes with the heat
semigroup, giving injectivity before any field form is introduced. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Band

open UniqueCFT.GNS.Spectrum UniqueCFT.Diamond.Domain Filter Set
open scoped Real InnerProductSpace Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {U : OneParameterUnitaryGroup E} {n : ℕ} {x : E} {f g : TestLine}

variable {A : E →L[ℂ] E} {h : ℝ}

theorem time_time (U : OneParameterUnitaryGroup E) (t : ℝ) : PreservesTime U (U.U t) := by
  intro s y
  rw [← ContinuousLinearMap.comp_apply, ← U.add, ← ContinuousLinearMap.comp_apply,
    ← U.add, add_comm]

theorem time_inner (U : OneParameterUnitaryGroup E) (t : ℝ) (x y : E) :
    ⟪x, U.U t y⟫_ℂ = ⟪U.U (-t) x, y⟫_ℂ := by
  rw [← inner_group U (-t) x, ← ContinuousLinearMap.comp_apply, ← U.add,
    neg_add_cancel, U.zero, one_apply_eq_self]

theorem adjoint_time (hA : PreservesTime U A) : PreservesTime U A.adjoint := by
  intro t y
  apply ext_inner_left ℂ
  intro z
  rw [ContinuousLinearMap.adjoint_inner_right, time_inner, time_inner,
    ContinuousLinearMap.adjoint_inner_right, hA]

theorem commute_packet (hA : PreservesTime U A) (f : TestLine) (x : E) :
    A (packet U f x) = packet U f (A x) := by
  rw [packet_apply, packet_apply, ← A.integral_comp_comm (integrable_group U _ _)]
  simp only [map_smul, hA _ _]

theorem packet_time (U : OneParameterUnitaryGroup E) (f : TestLine) :
    PreservesTime U (packet U f) :=
  fun t x => (commute_packet (time_time U t) f x).symm

theorem map_low (hA : PreservesTime U A) (hx : x ∈ low U n) : A x ∈ low U n := by
  have hm : low U n ≤ (low U n).comap A.toLinearMap := by
    apply low_le ((closed_low U n).preimage A.continuous)
    intro f hf y
    change A (packet U f y) ∈ low U n
    rw [commute_packet hA]
    exact mem_low U hf _
  exact hm hx

theorem map_space (hA : PreservesTime U A) (hx : x ∈ space U n) : A x ∈ space U n := by
  refine ⟨map_low hA hx.1, (Submodule.mem_orthogonal _ _).mpr ?_⟩
  intro y hy
  rw [← ContinuousLinearMap.adjoint_inner_left]
  exact (Submodule.mem_orthogonal _ _).mp hx.2 _ (map_low (adjoint_time hA) hy)

theorem proj_commute (hA : PreservesTime U A) (n : ℕ) (x : E) :
    proj U n (A x) = A (proj U n x) := by
  refine Submodule.eq_starProjection_of_mem_orthogonal (map_space hA (proj_mem U n x)) ?_
  rw [← map_sub]
  refine (Submodule.mem_orthogonal _ _).mpr fun y hy => ?_
  rw [← ContinuousLinearMap.adjoint_inner_left]
  exact (Submodule.mem_orthogonal _ _).mp
    (Submodule.sub_starProjection_mem_orthogonal (K := space U n) x) _
    (map_space (adjoint_time hA) hy)

theorem proj_time (U : OneParameterUnitaryGroup E) (n : ℕ) : PreservesTime U (proj U n) :=
  fun t => proj_commute (time_time U t) n

theorem proj_heat (hU : PositiveSpectrum U) (n : ℕ) (hh : 0 ≤ h) (x : E) :
    proj U n ((groupHeat hU).T h x) = (groupHeat hU).T h (proj U n x) :=
  proj_commute (U := U) (A := continuation hU (vertical h))
    (continuation_commute hU (by simpa using hh)) n x

theorem lift_time (U : OneParameterUnitaryGroup E) (n : ℕ) (h : ℝ) :
    PreservesTime U (lift U n h) :=
  (packet_time U (inverseTest n h)).comp (proj_time U n)

theorem lift_mem (U : OneParameterUnitaryGroup E) (n : ℕ) (h : ℝ) (x : E) :
    lift U n h x ∈ space U n :=
  map_space (A := packet U (inverseTest n h)) (x := proj U n x)
    (packet_time U (inverseTest n h)) (proj_mem U n x)

theorem lift_heat (hU : PositiveSpectrum U) (n : ℕ) (hh : 0 ≤ h) (x : E) :
    lift U n h ((groupHeat hU).T h x) = proj U n x := by
  rw [lift, ContinuousLinearMap.comp_apply, proj_heat hU n hh]
  have he := commute_packet (U := U) (A := continuation hU (vertical h))
    (continuation_commute hU (by simpa using hh)) (inverseTest n h) (proj U n x)
  exact he.symm.trans (heat_lift hU n hh x)

theorem heat_injective (hU : PositiveSpectrum U) (hh : 0 ≤ h) :
    Function.Injective ((groupHeat hU).T h) := by
  intro y z he
  refine eq_of_proj hU fun i => ?_
  rw [← lift_heat hU i hh y, ← lift_heat hU i hh z, he]

theorem smooth (hU : PositiveSpectrum U) (hx : x ∈ space U n) : SmoothVector U x := by
  have hs := smooth_heat hU one_pos (lift U n 1 x)
  rwa [heat_lift hU n zero_le_one, proj_eq_self hx] at hs

theorem energy_mem (hU : PositiveSpectrum U) (hx : x ∈ space U n) :
    energy U x ∈ space U n := by
  have he := ((proj_time U n).preserves_energy (smooth hU hx).mem).2
  rw [proj_eq_self hx] at he
  exact Submodule.starProjection_eq_self_iff.mp he.symm

end StressTensor.IsingIII.RealTime.Band
end
