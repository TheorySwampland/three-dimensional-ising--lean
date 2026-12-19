module

public import StressTensor.IsingIII.StarCore.Motion.Main
import UniqueCFT.Conformal.Domain.FutureRescale

/-! Chronological intervals in physical coordinates. The standard
double cone has tips at minus and plus the unit time vector. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.StarCore

open UniqueCFT UniqueCFT.GNS.Spectrum QFTInfra.Foundation
open QFTInfra.Foundation.Minkowski

def interval (p q : Point 2) : Set (Point 2) :=
  {x | x - p ∈ openFutureCone 2 ∧ q - x ∈ openFutureCone 2}

namespace Interval

theorem future_iff (x : Point 2) :
    x ∈ openFutureCone 2 ↔ Real.sqrt (x 1 ^ 2 + x 2 ^ 2) < x 0 := by
  simp only [openFutureCone, Set.mem_ofPred_eq, square_eq, Fin.sum_univ_two,
    Fin.succ_zero_eq_one, show (1 : Fin 2).succ = 2 from rfl]
  constructor
  · rintro ⟨ht, hs⟩
    exact (Real.sqrt_lt' ht).mpr (by linarith)
  · intro h
    have ht := (Real.sqrt_nonneg _).trans_lt h
    exact ⟨ht, by linarith [(Real.sqrt_lt' ht).mp h]⟩

theorem standard : interval (-Diamond.time) Diamond.time = DoubleCone.cone := by
  ext x
  simp only [interval, Set.mem_ofPred_eq, future_iff, DoubleCone.cone, Pi.sub_apply, Pi.neg_apply,
    Diamond.time_zero, show Diamond.time 1 = 0 from rfl, show Diamond.time 2 = 0 from rfl,
    neg_zero, sub_zero, zero_sub, neg_sq]
  rw [← lt_sub_iff_add_lt, abs_lt]
  constructor <;> rintro ⟨h, k⟩ <;> constructor <;> linarith

theorem image (g : Point 2 → Point 2) (hg : Function.Surjective g)
    (hf : ∀ x y, g x - g y ∈ openFutureCone 2 ↔ x - y ∈ openFutureCone 2)
    (p q : Point 2) : g '' interval p q = interval (g p) (g q) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨(hf y p).mpr hy.1, (hf q y).mpr hy.2⟩
  · intro hx
    obtain ⟨y, rfl⟩ := hg x
    exact ⟨y, ⟨(hf y p).mp hx.1, (hf q y).mp hx.2⟩, rfl⟩

theorem translate (p q a : Point 2) :
    (fun x => x + a) '' interval p q = interval (p + a) (q + a) :=
  image _ (Homeomorph.addRight a).surjective (fun x y => by
    change x + a - (y + a) ∈ openFutureCone 2 ↔ _
    rw [add_sub_add_right_eq_sub]) p q

theorem dilate (p q : Point 2) {r : ℝ} (hr : 0 < r) :
    (fun x : Point 2 => r • x) '' interval p q = interval (r • p) (r • q) := by
  refine image _ (fun x => ⟨r⁻¹ • x, smul_inv_smul₀ hr.ne' x⟩) ?_ p q
  intro x y
  rw [← smul_sub]
  refine ⟨fun h => ?_, Diamond.Future.future_smul_pos hr⟩
  simpa only [inv_smul_smul₀ hr.ne'] using Diamond.Future.future_smul_pos (inv_pos.mpr hr) h

end Interval

theorem ConeImage.vertical_interval {t : ℝ} (ht : 0 < t) :
    ConeImage (interval 0 (t • Diamond.time)) := by
  have hc := ConeImage.cone.translate Diamond.time
  rw [← Interval.standard, Interval.translate, neg_add_cancel, ← two_smul ℝ] at hc
  have hs := hc.dilate (t / 2) (half_pos ht)
  rw [Interval.dilate _ _ (half_pos ht), smul_zero, smul_smul, div_mul_cancel₀ _ two_ne_zero] at hs
  exact hs

end StressTensor.IsingIII.StarCore
end
