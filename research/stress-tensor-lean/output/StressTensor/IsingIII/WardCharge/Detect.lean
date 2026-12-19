module

public import StressTensor.IsingIII.WardCharge.Parts
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Local magnetic product windows detect equality at any continuity point.
Their full product of closed supports fits in the prescribed neighborhood. -/

@[expose] public section
namespace StressTensor.IsingIII.WardCharge

open MeasureTheory Filter Metric QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT (wardProduct tsupport_wardProduct contDiff_wardProduct)
open scoped Topology

variable {m : ℕ} {y : Config 2 m}

private theorem exists_window {U : Set (Config 2 m)} (hU : U ∈ 𝓝 y) :
    ∃ f : Fin m → RealTest, IsCompactFamily f ∧
      (∀ z : Config 2 m, (∀ i, z i ∈ tsupport (f i : Point 2 → ℝ)) → z ∈ U) ∧
      (∀ z, 0 ≤ wardProduct f z) ∧ wardProduct f y = 1 := by
  obtain ⟨r, hr, hb⟩ := nhds_basis_closedBall.mem_iff.mp hU
  let b (i : Fin m) : ContDiffBump (y i) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let f : Fin m → RealTest := fun i => (b i).hasCompactSupport.toSchwartzMap (b i).contDiff
  have hs (i : Fin m) : tsupport (f i : Point 2 → ℝ) = closedBall (y i) r :=
    (b i).tsupport_eq
  refine ⟨f, fun i => (b i).hasCompactSupport, ?_, ?_, ?_⟩
  · intro z hz
    refine hb (mem_closedBall.mpr ((dist_pi_le_iff hr.le).mpr fun i => ?_))
    exact mem_closedBall.mp ((hs i) ▸ hz i)
  · exact fun z => Finset.prod_nonneg fun i _ => (b i).nonneg
  · exact Finset.prod_eq_one fun i _ =>
      (b i).one_of_mem_closedBall (mem_closedBall_self (b i).rIn_pos.le)

/-- Test the difference against a nonnegative product bump where it keeps
its sign. This argument does not impose any time ordering on the slots. -/
theorem eq_of_windows {F G : Config 2 m → ℝ} {U : Set (Config 2 m)}
    (hF : ContinuousAt F y) (hG : ContinuousAt G y) (hU : U ∈ 𝓝 y)
    (h : ∀ f : Fin m → RealTest, IsCompactFamily f →
      (∀ z : Config 2 m, (∀ i, z i ∈ tsupport (f i : Point 2 → ℝ)) → z ∈ U) →
      Integrable (fun z => F z * wardProduct f z) volume ∧
      Integrable (fun z => G z * wardProduct f z) volume ∧
      (∫ z, F z * wardProduct f z) = ∫ z, G z * wardProduct f z) : F y = G y := by
  by_contra hn
  have hp : 0 < (F y - G y) * (F y - G y) := mul_self_pos.mpr (sub_ne_zero.mpr hn)
  have he : ∀ᶠ z in 𝓝 y, 0 < (F y - G y) * (F z - G z) :=
    continuousAt_const.eventually_lt (continuousAt_const.mul (hF.sub hG)) hp
  obtain ⟨f, hf, hs, hnn, hy⟩ := exists_window (inter_mem hU he)
  obtain ⟨hi, hj, hv⟩ := h f hf fun z hz => (hs z hz).1
  let g := fun z => (F y - G y) * (F z * wardProduct f z - G z * wardProduct f z)
  have hg : Integrable g volume := (hi.sub hj).const_mul _
  have hgn : 0 ≤ g := by
    intro z
    unfold g
    rw [← sub_mul, ← mul_assoc]
    by_cases hz : z ∈ tsupport (wardProduct f)
    · exact mul_nonneg (le_of_lt (hs z (tsupport_wardProduct f hz)).2) (hnn z)
    · simp [image_eq_zero_of_notMem_tsupport hz]
  have hw := (contDiff_wardProduct f).continuous.continuousAt (x := y)
  have hc : ContinuousAt g y := continuousAt_const.mul ((hF.mul hw).sub (hG.mul hw))
  have hgy : 0 < g y := by simpa only [g, hy, mul_one] using hp
  have hpos : 0 < ∫ z, g z := (integral_pos_iff_support_of_nonneg hgn hg).mpr
    (volume.measure_pos_of_mem_nhds (hc.eventually_ne hgy.ne'))
  unfold g at hpos
  rw [integral_const_mul, integral_sub hi hj, hv, sub_self, mul_zero] at hpos
  exact lt_irrefl _ hpos

end StressTensor.IsingIII.WardCharge
