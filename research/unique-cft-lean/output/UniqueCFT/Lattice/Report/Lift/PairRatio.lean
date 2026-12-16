module

public import UniqueCFT.Lattice.Report.Lift.PairLimit
import NonzeroQFT.AtlasUpperCubeGeometry

/-! Every observed cylinder has positive mass. The normalized pair
recovers a radial reading at each individual table, with no exceptional
set and with the original radial modulus. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Lift

open QFTModel.Ising3D Filter Radial
open ConstructiveQFT.Model.Ising3D.ScalingLimit (eventually_subset_box)
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s : ℕ → ℕ} {W : ∀ j, Allowed P (s j)} {μ : FieldLaw} {K : Kernel P.menu.A}
    {v : Weight} {C ε : ℝ} {f : (Site → P.menu.A) → ℝ}

namespace Mixed

variable (h : Mixed s W μ K) (a : P.menu.A) (hf : BoxBound v C f) (x : Site → P.menu.A)

include h hf

theorem pair_error (m : ℕ) :
    |pair μ K a f (box m) x / Projection.mass μ K (box m) x - f x| ≤ C * v.value⁻¹ ^ m := by
  have hp := (pow_pos (half_pos P.menu.pos) _).trans_le (h.mass_lower (box m) x)
  rw [div_sub' hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp]
  refine le_of_tendsto (((h.pair_limit a hf (box m) x).sub tendsto_const_nhds).abs) ?_
  filter_upwards [eventually_subset_box (box m)] with j hj
  have hs : box m ⊆ box j := hj
  rw [← h.average_indicator a (box m) x hs]
  unfold paired average
  rw [Finset.mul_sum,Finset.sum_mul,←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
  let y := Update.fill (box j) a z
  let q := priorMass μ K a (box j) z
  change |q * (f y * indicator (box m) x y) - q * indicator (box m) x y * f x| ≤
    C * v.value⁻¹ ^ m * (q * indicator (box m) x y)
  have hq : 0 < q := h.prior_pos a _ z
  by_cases hy : ∀ i ∈ box m, y i = x i
  · rw [indicator,ite_eq_left hy,mul_one,mul_one,←mul_sub,
      abs_mul,abs_of_pos hq,mul_comm (C * _)]
    exact mul_le_mul_of_nonneg_left (hf.localize _ _ _ hy) hq.le
  simp [indicator,hy]

theorem pair_ratio :
    Tendsto (fun m => pair μ K a f (box m) x / Projection.mass μ K (box m) x)
      atTop (𝓝 (f x)) := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr v.pos.le) v.decay).const_mul C
  rw [mul_zero] at ht
  exact Metric.tendsto_nhds.mpr fun ε he => (ht.eventually_lt_const he).mono fun m hm =>
    (Real.dist_eq _ _).trans_lt ((h.pair_error a hf x m).trans_lt hm)

end Mixed

theorem Fixed.pair_ratio {i : P.menu.I} {n : ℕ} {hn : 0 < n} {Δ : ℝ}
    (h : Fixed P i μ n hn Δ K) (a : P.menu.A) (hf : BoxBound v C f) (x : Site → P.menu.A) :
    Tendsto (fun m => pair μ K a f (box m) x / Projection.mass μ K (box m) x)
      atTop (𝓝 (f x)) := by
  obtain ⟨_,_,_,_,hm⟩ := h.realized
  exact hm.pair_ratio a hf x

end UniqueCFT.Report.Lift
end
