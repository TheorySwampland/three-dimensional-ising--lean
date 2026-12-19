module

public import StressTensor.IsingIII.TTT.Wick.Spin.Frame

/-! Coordinate derivatives of the real components of the spin edge
along arbitrary paths through separated endpoints. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.Wick.Spin

open Matrix QFTInfra.Foundation Filter
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint.Wick
open scoped Topology ContDiff

variable {a : ℝ → Point 2} {v x y : Point 2}

/-- Real components before taking the Pauli combination. -/
def components (x y : Point 2) (b c : Port) : Point 2 := fun i =>
  endpoint (word b) (word c) (fun p q => -propagator [i] p q) x y

private theorem jet_path (h : a 0 ≠ 0) (hv : HasDerivAt a v 0) (w : Word) :
    HasDerivAt (fun t => jet w (a t)) (∑ i : Index, v i * jet (i :: w) (a 0)) 0 := by
  have hd := ((jet_smooth h w).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hv
  have he : ∑ i : Index, v i • (Pi.single i 1 : Point 2) = v := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  apply hd.congr_deriv
  conv => lhs; rw [← he, map_sum]
  simp only [map_smul, smul_eq_mul, jet, diff]

private theorem gradient_last (h : x ≠ y) (b c : Port) (i : Index) :
    components x y b c i =
      -((-1 : ℝ) ^ (word c).length *
        jet (word b ++ word c ++ [i]) (x - y) / (4 * Real.pi)) := by
  rw [components, endpoint_gamma h, jet_append_single (sub_ne_zero.mpr h)]

theorem components_left (h : x ≠ y) (ha : a 0 = x) (hv : HasDerivAt a v 0) (b : Port) :
    HasDerivAt (fun t => components (a t) y none b)
      (∑ i : Index, v i • components x y (some i) b) 0 := by
  apply hasDerivAt_pi.mpr
  intro k
  have hd := jet_path (a := fun t => a t - y) (by rw [ha]; exact sub_ne_zero.mpr h)
    (hv.sub_const y) (word b ++ [k])
  rw [ha] at hd
  have ht := ((hd.const_mul ((-1 : ℝ) ^ (word b).length)).div_const (4 * Real.pi)).fun_neg
  refine (ht.congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_neg_distrib, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, gradient_last h]
    simp only [word, List.cons_append, List.nil_append]
    ring
  · filter_upwards [hv.continuousAt.eventually_ne (by rwa [ha] : a 0 ≠ y)] with t ht'
    rw [gradient_last ht', word, List.nil_append]

theorem components_right (h : x ≠ y) (ha : a 0 = y) (hv : HasDerivAt a v 0) (b : Port) :
    HasDerivAt (fun t => components x (a t) b none)
      (∑ i : Index, v i • components x y b (some i)) 0 := by
  apply hasDerivAt_pi.mpr
  intro k
  have hd := jet_path (a := fun t => x - a t) (by rw [ha]; exact sub_ne_zero.mpr h)
    (hv.const_sub x) (k :: word b)
  rw [ha] at hd
  have ht := (hd.div_const (4 * Real.pi)).fun_neg
  refine (ht.congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [Finset.sum_div, ← Finset.sum_neg_distrib, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, components, endpoint_gamma h, word,
      ← jet_append_single (sub_ne_zero.mpr h) (k :: word b) i]
    simp [List.cons_append]
    ring
  · filter_upwards [hv.continuousAt.eventually_ne (by rw [ha]; exact h.symm : a 0 ≠ x)] with t ht'
    simp [components, endpoint_gamma ht'.symm, word]

end StressTensor.IsingIII.TTT.Wick.Spin
end
