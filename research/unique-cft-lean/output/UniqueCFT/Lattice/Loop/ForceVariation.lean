module

public import UniqueCFT.Lattice.Loop.ForceFree
public import UniqueCFT.Lattice.Loop.ForceTipAverage
public import UniqueCFT.Selection.PotentialFilletAverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The radial variation on one side, without the work of the
opposite shoulder. The error is uniform over the whole angular
interval, while the cap term is averaged with its original weight. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop

open MeasureTheory Set Real Filter QFTModel.Ising3D Entropy.Sweep WingMotion FiniteArm

def freeMean (ν : CriticalState) (α p ε t : ℝ) :=
  ∫ u in Ioc 0 1, workDensity p u * smooth α (freeSlope (planeEntropy ν) (ε*u)) t

def freeCost (K c : ℝ) := 4 * (K+1) * (8/c^2 + 4)

variable {ν : CriticalState} {α η c D K A X ε β : ℝ}

private theorem losses {B F : ℝ} (hε : ε ∈ Ioc 0 1) (hb : β ∈ Ioc 0 ε)
    (hA : 0 ≤ A) (hX : 0 ≤ X) (hB : 1 ≤ B) (hF : F ∈ Icc 0 X) :
    β * F + 4 * (64 * A * (2 * β) ^ (1/32 : ℝ) * B) ≤
      (X + 512 * A) * ε ^ (1/32 : ℝ) * B := by
  have he : ε ≤ ε ^ (1/32 : ℝ) :=
    self_le_rpow_of_le_one hε.1.le hε.2 (by norm_num)
  have hu := mul_le_mul hb.2 hF.2 hF.1 hε.1.le
  have hh := (mul_le_mul_of_nonneg_right he hX).trans
    (le_mul_of_one_le_right (mul_nonneg (rpow_nonneg hε.1.le _) hX) hB)
  have hl := rpow_le_rpow (mul_pos two_pos hb.1).le
    (mul_le_mul_of_nonneg_left hb.2 two_pos.le) (by norm_num : (0:ℝ) ≤ 1/32)
  rw [mul_rpow two_pos.le hε.1.le] at hl
  have hc := hl.trans (mul_le_mul_of_nonneg_right
    (rpow_le_self_of_one_le (by norm_num) (by norm_num)) (rpow_nonneg hε.1.le _))
  linarith only [hu,hh,mul_le_mul_of_nonneg_right hc (mul_nonneg hA (zero_le_one.trans hB))]

theorem FarArmBound.free (h : FarArmBound ν α η c D K A)
    (hα : 0 < α) (hη : η < π) (hc : 0 < c) (hD : 0 ≤ D) (hK : 0 ≤ K) (hA : 0 ≤ A)
    (hε : ε ∈ Ioc 0 1) (hε' : 2*ε ≤ η) (hb : β ∈ Ioc 0 ε)
    (t : ℝ) (hx : pairReading ν α t ∈ Icc 0 X) :
    tailMean ν α β t -
      (pairReading ν α t + (X+512*A) * ε^(1/32:ℝ) * (1 + armReading ν α 1 t)) -
      (4*(K+1)) * tipMean ν α c (2*β) t ≤ smooth α (freeSlope (planeEntropy ν) β) t ∧
    smooth α (freeSlope (planeEntropy ν) β) t ≤ 2 * smooth α (straightLog (planeEntropy ν)) t := by
  have he : 2 * β ∈ Ioc 0 η :=
    ⟨mul_pos two_pos hb.1,(mul_le_mul_of_nonneg_left hb.2 two_pos.le).trans hε'⟩
  obtain ⟨hi,hh⟩ := h.solo hα hη hc hD hK hA he t
  have hp : β < π := by linarith only [hb.1,he.2,hη]
  obtain ⟨_,hl,hu⟩ := free_bounds ν hα ⟨hb.1,hb.2.trans hε.2⟩ hp t hi
  have hj : 1 ≤ 1 + armReading ν α 1 t :=
    le_add_of_nonneg_right (smooth_nonneg hα (fun s => (latticeSecant.bounds ν zero_lt_one s).1) t)
  exact ⟨by linarith only [hl,hh,losses hε hb hA (hx.1.trans hx.2) hj hx],hu⟩

theorem FarArmBound.average {p C δ : ℝ} (h : FarArmBound ν α η c D K A)
    (hα : 0 < α) (hη : η < π) (hc : 0 < c) (hc' : c ≤ 1)
    (hD : 0 ≤ D) (hK : 0 ≤ K) (hA : 0 ≤ A)
    (hr : Reserve p C δ) (hp : p ≤ 1/12) (hε : ε ∈ Ioc 0 δ) (hε' : 2*ε ≤ η)
    (t : ℝ) (hx : pairReading ν α t ∈ Icc 0 X) :
    IntegrableOn (fun u => workDensity p u *
      smooth α (freeSlope (planeEntropy ν) (ε*u)) t) (Ioc 0 1) ∧
    retainedReading ν α p C ε t - pairReading ν α t +
      (reserve p C ε - p - freeCost K c * (p + ε^(1/12:ℝ))) * capMean ν α p ε t -
      (X + 512*A) * ε^(1/32:ℝ) * (1 + armReading ν α 1 t) ≤ freeMean ν α p ε t := by
  have hp' := hp.trans_lt (by norm_num : (1/12:ℝ) < 1)
  obtain ⟨hg,hg'⟩ := tailMean_average ν hα hr hp' hε t
  obtain ⟨hh,hh'⟩ := tipMean_average_double ν hα hr.power hp hc hc' hε.1 t
  have hm := freeSlope_smooth (planeStripEntropy ν)
    (measurable_const (a := ε) |>.mul measurable_id) α t
  obtain ⟨hi,hl⟩ := average_lower hr.power hp' hm hg hh
    (fun u hu => h.free hα hη hc hD hK hA ⟨hε.1,hε.2.trans hr.small.le⟩ hε'
      ⟨mul_pos hε.1 hu.1,mul_le_of_le_one_right hε.1.le hu.2⟩ t hx)
  refine ⟨hi,?_⟩
  simp only [Pi.mul_apply,id_eq] at hl
  unfold freeCost freeMean
  linarith only [hg',hl,mul_le_mul_of_nonneg_left hh' (by positivity : 0 ≤ 4*(K+1))]

end UniqueCFT.Selection.Loop
end
