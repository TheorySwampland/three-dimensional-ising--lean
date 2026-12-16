module

public import UniqueCFT.Lattice.Signed.CombinationLinear
import Mathlib.Tactic.Ring

/-! Multilinear expansion of the signed determinant under a finite
combination of magnetic probes at each end. Keep the four sums nested,
so that each coefficient bound can be applied separately. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open QFTModel.Ising3D

variable {k l n m : ℕ} (ν : CriticalState) (p : NormalizationTest)
    (hn : 0 < n) (f : Fin k → RealTest) (c : Fin k → ℝ)

include hn in
private theorem combination_first (G : SpinConfiguration → ℝ) {H J : SpinConfiguration → ℝ}
    (hh : Continuous H) (hj : Continuous J) :
    spinDet ν (sinhSum ν p n f c) G H J =
      ∑ i, c i * spinDet ν (sinhReading ν p n (f i)) G H J := by
  rw [spinDet, spinCov_sinhSum_left ν p hn f c hh, spinCov_sinhSum_left ν p hn f c hj,
    Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [spinDet]
  ring

include hn in
private theorem combination_second (F : SpinConfiguration → ℝ) {H J : SpinConfiguration → ℝ}
    (hh : Continuous H) (hj : Continuous J) :
    spinDet ν F (sinhSum ν p n f c) H J =
      ∑ i, c i * spinDet ν F (sinhReading ν p n (f i)) H J := by
  rw [spinDet, spinCov_sinhSum_left ν p hn f c hh, spinCov_sinhSum_left ν p hn f c hj,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [spinDet]
  ring

include hn in
private theorem combination_third {F G : SpinConfiguration → ℝ} (hf : Continuous F)
    (hg : Continuous G) (J : SpinConfiguration → ℝ) :
    spinDet ν F G (sinhSum ν p n f c) J =
      ∑ i, c i * spinDet ν F G (sinhReading ν p n (f i)) J := by
  rw [spinDet, spinCov_sinhSum_right ν p hn f c hf, spinCov_sinhSum_right ν p hn f c hg,
    Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [spinDet]
  ring

include hn in
private theorem combination_fourth {F G : SpinConfiguration → ℝ} (hf : Continuous F)
    (hg : Continuous G) (H : SpinConfiguration → ℝ) :
    spinDet ν F G H (sinhSum ν p n f c) =
      ∑ i, c i * spinDet ν F G H (sinhReading ν p n (f i)) := by
  rw [spinDet, spinCov_sinhSum_right ν p hn f c hf, spinCov_sinhSum_right ν p hn f c hg,
    Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [spinDet]
  ring

include hn in
theorem spinDet_sinhSum (hm : 0 < m) (g : Fin l → RealTest)
    (d : Fin k → ℝ) (e q : Fin l → ℝ) :
    spinDet ν (sinhSum ν p n f c) (sinhSum ν p n f d) (sinhSum ν p m g e) (sinhSum ν p m g q) =
      ∑ i, c i * ∑ j, d j * ∑ x, e x * ∑ y, q y *
        spinDet ν (sinhReading ν p n (f i)) (sinhReading ν p n (f j))
          (sinhReading ν p m (g x)) (sinhReading ν p m (g y)) := by
  have he := sinhSum_continuous ν p hm g e
  have hq := sinhSum_continuous ν p hm g q
  rw [combination_first ν p hn f c _ he hq]
  refine Finset.sum_congr rfl fun i _ => congrArg (c i * ·) ?_
  rw [combination_second ν p hn f d _ he hq]
  refine Finset.sum_congr rfl fun j _ => congrArg (d j * ·) ?_
  have hi := combination_continuous ν p hn (f i)
  have hj := combination_continuous ν p hn (f j)
  rw [combination_third ν p hm g e hi hj]
  refine Finset.sum_congr rfl fun x _ => congrArg (e x * ·) ?_
  exact combination_fourth ν p hm g q hi hj _

end UniqueCFT.Mixing

end
