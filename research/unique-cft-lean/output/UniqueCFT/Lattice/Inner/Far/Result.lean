module

public import UniqueCFT.Lattice.Inner.Far.Doubling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The fixed critical lattice supplies the finite-arm comparison at
every sufficiently small aperture, uniformly in the sector edge.
The constants are independent of the inradius and the time center. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop

open MeasureTheory Set Real QFTModel.Ising3D
open UniqueCFT.Entropy.Sweep.Inner.Far FiniteArm WingMotion

variable {α η η' c D K A : ℝ}

theorem FarArmBound.restrict {ν : CriticalState} (h : FarArmBound ν α η c D K A)
    (he : η' ≤ η) : FarArmBound ν α η' c D K A :=
  fun β hβ => h β ⟨hβ.1,hβ.2.trans he⟩

theorem exists_farArmBound (ν : CriticalState) (hα : 0 < α) (ha : α ≤ 1/8) :
    ∃ K A : ℝ, 0 ≤ K ∧ 0 ≤ A ∧ FarArmBound ν α (1/1000000) (1/128) 8 K A := by
  obtain ⟨C,hC,h⟩ := doubling ν
  let L := exp (α*log 2) / log 2
  let R := log 2 * exp (α*log 2)
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have hL : 0 < L := div_pos (exp_pos _) h₂
  have hR : 0 < R := mul_pos h₂ (exp_pos _)
  refine ⟨L*16*R,L*C*50000,by positivity,by positivity,?_⟩
  intro β hβ b hb t
  have hp : b ∈ Ioc 0 1 := ⟨hb.1,by linarith only [hb.2,hβ.2]⟩
  have hx := hb.1
  have hy := hβ.1
  obtain ⟨hi,hc⟩ := supply_smooth ν hα ha hp t
  obtain ⟨hw,hs⟩ := sector_window ν hα hβ (by positivity : 0 ≤ 2*b*(8/β))
    (shell_log_measurable ν β b) (shellLog_nonneg _ _ _ hb.1) (hi.scale (C*b^(1/4:ℝ)))
    (fun x => ⟨shell_integrable_time ν hβ hb _ _,h β hβ b hb x⟩)
  refine ⟨hw,hs.trans ?_⟩
  rw [PolygonLabel.smooth_scale,mul_add L]
  refine add_le_add ?_ (le_of_eq (by unfold R; ring))
  have ht : 0 ≤ 1+armReading ν α 1 t :=
    add_nonneg zero_le_one (unit_reading_nonneg ν hα t)
  have hb' : b^(1/4:ℝ) * b^(-(1/8):ℝ) ≤ b^(1/32:ℝ) := by
    rw [← rpow_add hb.1]
    exact rpow_le_rpow_of_exponent_ge hb.1 hp.2 (by norm_num)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc
      (show 0 ≤ C*b^(1/4:ℝ) by positivity)) hL.le).trans ((le_of_eq (by ring)).trans
    (mul_le_mul_of_nonneg_right hb' (show 0 ≤ L*C*50000*(1+armReading ν α 1 t) by positivity)))

end UniqueCFT.Selection.Loop
end
