module

public import UniqueCFT.Lattice.Sharp.Increment
import NonGaussianQFT.Fourier.Energy
import NonGaussianQFT.Scale.Ratio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Translating the near end of a long two-point function by a fixed
lattice displacement changes it by a relative error tending to zero,
uniformly in the direction of the remote spin. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Response

open Filter
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open scoped Topology

variable (ν : CriticalState)

/-- A local scale compared with the long correlation in an arbitrary
direction. Only an absolute ratio between the radii is needed. -/
theorem exists_direction_bound :
    ∃ C > 0, ∀ (m : ℕ), 0 < m → ∀ y : Site, latticeRadius y ≤ 16*m →
      axialCorrelation ν m ≤ C * spinCorrelation ν y := by
  obtain ⟨K,hk,hu⟩ := ν.hasEnergyBound.exists_axial_lower_ratio ν.selectionMMS
  refine ⟨K * 48^2, by positivity, ?_⟩
  intro m hm y hy
  have he := hu m (48*m) hm (by omega)
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_div_cancel_right₀ _ (by positivity : (m : ℝ) ≠ 0)] at he
  have hsum : (∑ i, (y i).natAbs) ≤ 48*m := by
    refine (Finset.sum_le_sum fun i _ => show (y i).natAbs ≤ 16*m from
      (Finset.le_sup (f := fun j => (y j).natAbs) (Finset.mem_univ i)).trans hy).trans ?_
    simp
    omega
  have hd := (ν.axial_antitone hsum).trans (ν.axial_le_spinCorrelation y)
  exact ((div_le_iff₀ (ν.hasEnergyBound.axial_pos ν.selectionMMS _)).mp he).trans
    (mul_le_mul_of_nonneg_left hd (by positivity))

theorem tendsto_relative_shift {ι : Type*} {l : Filter ι} {y : ι → Site}
    (hy : Tendsto (fun i => latticeRadius (y i)) l atTop) (x : Site) :
    Tendsto (fun i => spinCorrelation ν (y i - x) / spinCorrelation ν (y i)) l (𝓝 1) := by
  obtain ⟨C,hC,hb⟩ := exists_direction_bound ν
  let m (i : ι) := latticeRadius (y i) / 8
  have hm : Tendsto m l atTop := by
    refine tendsto_atTop.mpr fun n => ?_
    filter_upwards [hy.eventually (eventually_ge_atTop (8*n))] with i hi
    unfold m
    omega
  let u (i : ι) := spinCorrelation ν (y i - x) / spinCorrelation ν (y i) - 1
  have ht : Tendsto (fun i => (u i)^2) l (𝓝 0) := by
    have hv : Tendsto (fun i => 12 * (latticeRadius x : ℝ) * C^2 / (m i : ℝ)) l (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hm)
    refine squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _) ?_ hv
    filter_upwards [hm.eventually (eventually_gt_atTop 0),
      hm.eventually (eventually_ge_atTop (latticeRadius x))] with i hi hx
    have h₁ : 8 * m i ≤ latticeRadius (y i) := by unfold m; omega
    have h₂ : latticeRadius (y i) ≤ 16 * m i := by unfold m at *; omega
    have hd : latticeRadius (y i - x - y i) ≤ latticeRadius x := by
      rw [sub_right_comm, sub_self, zero_sub]
      simp only [latticeRadius, Pi.neg_apply, Int.natAbs_neg, le_refl]
    have hinc := Sharp.correlation_increment ν h₁ hx hd
    have hu := pow_le_pow_left₀ (ν.spinCorrelation_nonneg _) (hb _ hi _ h₂) 2
    have hp := ν.hasEnergyBound.spinCorrelation_pos ν.selectionMMS (y i)
    unfold u
    rw [div_sub_one hp.ne', div_pow, div_le_div_iff₀ (by positivity) (by positivity),
      mul_comm, sub_sq_comm]
    apply hinc.trans
    exact (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 12 * (latticeRadius x : ℝ))).trans_eq
      (by ring)
  have hz : Tendsto u l (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero u).mpr
    simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_zero, Function.comp_def] using ht.sqrt
  simpa only [u, sub_add_cancel, zero_add] using hz.add_const 1

end UniqueCFT.Report.Response
end
