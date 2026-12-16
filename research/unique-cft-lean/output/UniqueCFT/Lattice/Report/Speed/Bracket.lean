module

public import UniqueCFT.Lattice.Report.Speed.Action
public import UniqueCFT.Lattice.Report.Speed.InputDecay
public import UniqueCFT.Lattice.Report.Speed.Canonical

/-! Exact vector form of the derivative on the true compact domain.
The first term gives the response at fixed gain. The second term is
the effect of changing the sensor gain. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.Step

open QFTModel.Ising3D Response.Block Filter
open scoped Classical

theorem cube_rate (w : Weight) (hw : w.value^8 * (3/4) < 1) : w.value^3 * (3/4) < 1 :=
  lt_of_le_of_lt (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ w.lo.le
    (by decide : 3 ≤ 8)) (by norm_num : (0 : ℝ) ≤ 3/4)) hw

set_option synthInstance.maxHeartbeats 100000 in
theorem derivative_bracket (w : Weight) (hw : w.value^8 * (3/4) < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
      {a : P.menu.A} (D : Step P n w a) (B : BlockMap P n w a D.slot D.parameter)
      {u : Space P.menu.A}, u ∈ B.domain → ∀ h : Space P.menu.A, D.derivativeLimit u h =
        (∑ k : Index n, Projection.bracket w a (D.reverse u (source w a h k.val))) +
          Projection.bracket w a (fun x => D.reverse u (D.response x u h 0) x) := by
  have hw' := cube_rate w hw
  filter_upwards [eventually_ge_atTop 32,source_inputs_decay w hw',
    response_inputs_decay w hw',inputs_reindex w hw'] with n hn hs hr hi
  intro ν p P a D B u hu h
  have hu' : u ∈ D.inputs := by rwa [D.inputs_eq_domain B]
  obtain ⟨_,_,hf⟩ := hs
  obtain ⟨_,_,hg⟩ := hr D
  refine Canonical.ext (a := a) (w := w) (D.derivative_layer B hn hw hu h)
    (Canonical.add (Canonical.sum _ (fun k _ => Canonical.bracket w.cube_decay (hf D hu' h k) a))
      (Canonical.bracket w.cube_decay (hg hu' h) a)) ?_
  intro x
  rw [D.derivative_series B hn hw hu,hi D hu' x h,map_add,map_sum]

end UniqueCFT.Report.Radial.Step
end
