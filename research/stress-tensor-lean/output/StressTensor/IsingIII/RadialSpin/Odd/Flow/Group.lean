module

public import StressTensor.IsingIII.RadialSpin.Odd.Buffer.Product
import Mathlib.Tactic.NormNum

/-! A common positive radius for a finite magnetic configuration inside
an open set. The distance and size bounds leave room for radial motion. -/

@[expose] public section
namespace StressTensor.IsingIII.RadialSpin.Odd

open Filter UniqueCFT.Radial QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {n : ℕ} {y : Config 2 n} {U : Set (Point 2)}

structure FlowGroup (y : Config 2 n) (r : ℝ) (U : Set (Point 2)) : Prop where
  injective : Function.Injective y
  mem : ∀ i, y i ∈ U
  pos : 0 < r
  small : r ≤ 1/1024
  apart : ∀ i j, i ≠ j → 8 * r < radius (y i - y j)
  local_ball : ∀ i, insideAt (y i) r ⊆ U

theorem eventually_flowGroup (hU : IsOpen U) (hy : Function.Injective y)
    (hi : ∀ i, y i ∈ U) : ∀ᶠ r in 𝓝[>] (0 : ℝ), FlowGroup y r U := by
  have hd : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i j, i ≠ j → 8 * r < radius (y i - y j) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ hn => (hn hij).elim
    have h : Tendsto (fun r : ℝ => 8 * r) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (a := (0 : ℝ)) (s := Set.Ioi 0) tendsto_id).const_mul (8 : ℝ)
    have hp := UniqueCFT.radius_pos_of_ne _ (sub_ne_zero.mpr (hy.ne hij))
    exact (h.eventually_lt_const hp).mono fun _ he _ => he
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1/1024), hd,
    Density.eventually_insideAt hU hi] with r hr ha hb
  exact ⟨hy, hi, hr.1, hr.2.le, ha, hb⟩

end StressTensor.IsingIII.RadialSpin.Odd
