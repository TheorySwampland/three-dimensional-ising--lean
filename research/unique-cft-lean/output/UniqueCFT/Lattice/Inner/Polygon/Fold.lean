module

public import UniqueCFT.Lattice.Inner.Polygon.Middle
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Fold the two halves of the actual polygon arc. The angular
slope has the exact side multiplier. Both remainders are independent
of the inradius, including for the square. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open Filter Set MeasureTheory Real
open UniqueCFT.Geometry.Polygon
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep Inner Loop QFTModel.Ising3D
open UniqueCFT.Entropy.Sweep.Inner.Polygon Shoulder WingMotion

namespace PolygonLabel

variable {ν : CriticalState} {n : ℕ} {α p a b q s θ φ : ℝ}


/-- At large exterior angles we only need a single smaller shoulder. -/
def shoulderSize (n : ℕ) (b : ℝ) := if turn n ≤ 2*b then turn n else b

def tipError (ν : CriticalState) (a s : ℝ) :=
  (Ioc 0 (a/2)).indicator (angularError ν a s)

theorem shoulderSize_pos (hn : 2 ≤ n) (hb : 0 < b) :
    0 < shoulderSize n b := by
  unfold shoulderSize
  split
  · exact (turn_half hn).1
  exact hb

theorem shoulderSize_le (n : ℕ) (hb : 0 < b) :
    shoulderSize n b ≤ 2*b ∧ shoulderSize n b ≤ turn n := by
  unfold shoulderSize
  split
  next h => exact ⟨h,le_rfl⟩
  next h => constructor <;> linarith only [hb,h]

theorem shoulderSize_mem (hn : 2 ≤ n) (hb : 0 < b) :
    shoulderSize n b ∈ Ioo 0 π :=
  ⟨shoulderSize_pos hn hb,(shoulderSize_le n hb).2.trans_lt
    ((turn_half hn).2.trans_lt (half_lt_self pi_pos))⟩

theorem tipError_nonneg (ν : CriticalState) (ha : a ∈ Ioo 0 π) (s θ : ℝ) :
    0 ≤ tipError ν a s θ := by
  unfold tipError
  by_cases hθ : θ ∈ Ioc 0 (a/2)
  · rw [indicator_of_mem hθ]
    exact angularError_nonneg ν ha hθ s
  rw [indicator_of_notMem hθ]

theorem tipError_integral (ν : CriticalState) (ha : a ∈ Ioo 0 π) (s : ℝ) :
    IntegrableOn (tipError ν a s) (Ioo 0 (π/2)) ∧
    (∫ θ in Ioo 0 (π/2), tipError ν a s θ) = solo ν a s := by
  have hs : Ioc 0 (a/2) ⊆ Ioo 0 (π/2) := fun _ hθ =>
    ⟨hθ.1,by linarith only [ha.2,hθ.2]⟩
  unfold tipError
  rw [integrableOn_indicator_iff measurableSet_Ioc.nullMeasurableSet,
    setIntegral_indicator measurableSet_Ioc,inter_eq_right.mpr hs,inter_eq_left.mpr hs]
  exact ⟨angularError_integrable ν ha.1 s,rfl⟩

theorem half_drop (ν : CriticalState) (hn : 2 ≤ n) (ht : exp s < q)
    (hp : p ∈ Ioc (0:ℝ) 1) (hb : b ∈ Ioc (0:ℝ) 1)
    (hθ : θ ∈ Ioo 0 (turn n/2)) :
    sin θ * ((exp s)^2 * radialDrop ν n q s θ) ≤
      fullCharge (planeEntropy ν) (exp s) θ +
      (tipError ν (shoulderSize n b) s θ + bandError ν p b (shoulderSize n b) s) := by
  have ha := shoulderSize_mem hn hb.1
  by_cases hu : θ ≤ shoulderSize n b / 2
  · have hh : θ ∈ Ioc 0 (shoulderSize n b/2) := ⟨hθ.1,hu⟩
    rw [tipError,indicator_of_mem hh]
    exact (tip_point ν ha (shoulderSize_le n hb.1).2 hh q s).trans
      (add_le_add_right (le_add_of_nonneg_right (bandError_nonneg ν p hb.1 ha s)) _)
  have hx : b ≤ turn n/2 := by
    unfold shoulderSize at hu
    split at hu
    · exact (hu hθ.2.le).elim
    next h => linarith only [h]
  have he : shoulderSize n b = b := by
    unfold shoulderSize at hu ⊢
    apply ite_eq_right
    intro h
    rw [ite_eq_left h] at hu
    exact hu hθ.2.le
  have hz : θ ∈ Ioo 0 π := ⟨hθ.1,by linarith only [hθ.2,(turn_half hn).2,pi_pos]⟩
  have hm := mul_le_of_le_one_left
    (mul_nonneg (sq_nonneg (exp s)) (radialDrop_nonneg ν hn ht hz)) (sin_le_one θ)
  apply hm.trans
  refine le_add_of_nonneg_of_le (charge_nonneg (planeStripEntropy ν) (exp_pos _) hz)
    (le_add_of_nonneg_of_le (tipError_nonneg ν ha _ _) ?_)
  rw [he] at hu ⊢
  exact middle_bound ν hn ht hp hb hx ⟨not_le.mp hu,hθ.2⟩

theorem folded_upper (ν : CriticalState) (hn : 2 ≤ n) (ht : exp s < q)
    (hp : p ∈ Ioc (0:ℝ) 1) (hb : b ∈ Ioc (0:ℝ) 1)
    (hθ : θ ∈ Ioo 0 (π/2)) :
    foldedArc n (exp s) (radialDrop ν n q s) θ ≤
      sideFactor n * fullProfile (planeEntropy ν) (exp s) θ +
        16 * (tipError ν (shoulderSize n b) s θ + bandError ν p b (shoulderSize n b) s) := by
  have ha := shoulderSize_mem hn hb.1
  have hz : 0 ≤ tipError ν (shoulderSize n b) s θ + bandError ν p b (shoulderSize n b) s :=
    add_nonneg (tipError_nonneg ν ha s θ) (bandError_nonneg ν p hb.1 ha s)
  have hf := (sideFactor_ge_pi hn)
  have hh := pi_pos.le.trans hf
  have hθ' : θ ∈ Ioo 0 π := ⟨hθ.1,hθ.2.trans (half_lt_self pi_pos)⟩
  unfold foldedArc
  by_cases hu : θ ∈ Ioo 0 (turn n/2)
  · rw [indicator_of_mem hu]
    have hw : radialWeight n θ ≤ tan (turn n / 2) * sin θ :=
      sub_le_self _ (sub_nonneg.mpr (cos_le_one _))
    have hr := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hw (radialDrop_nonneg ν hn ht hθ'))
      (by positivity : 0 ≤ 4 * (n:ℝ) * (exp s)^2)
    have hx := mul_le_mul_of_nonneg_left (half_drop ν hn ht hp hb hu) hh
    have hy := mul_le_mul_of_nonneg_right (sideFactor_bounds hn).2 hz
    unfold fullProfile sideFactor at *
    linarith only [hr,hx,hy]
  rw [indicator_of_notMem hu]
  exact add_nonneg (mul_nonneg hh (fullProfile_nonneg ν (exp_pos _) hθ))
    (mul_nonneg (by norm_num) hz)

end PolygonLabel
end UniqueCFT.Selection.FiniteArm
end
