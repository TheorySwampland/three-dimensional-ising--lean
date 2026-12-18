module

public import StressTensor.Affine.Exchange.Precision
public import StressTensor.Affine.Estimate
public import StressTensor.Local.Column
public import StressTensor.Local.Screen.Main
import IsingI.Harnack.Cut
import Mathlib.Tactic.Linarith

/-! Uniform dose bounds at the larger lattice width and exact identification
of the region updated by one column in an arbitrary order. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Activate

open QFTModel.Ising3D StressTensor.Affine StressTensor.Affine.Exchange
open UniqueCFT.Overlap UniqueCFT.Sharp
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (translate mem_translate)

variable {s t : ℕ} {D : Finset Site} {y : Site}

/-- Both orders of the two amplitudes are allowed. -/
def schedule (ν : CriticalState) (D : Finset Site) (s t : ℕ) (y : Site) :=
  level (label D t y) (min (amplitude ν s) (amplitude ν t))
    (max (amplitude ν s) (amplitude ν t))

theorem schedule_apply (ν : CriticalState) (Q : Finset (Label D t y)) (i : Site) :
    schedule ν D s t y Q i = amplitude ν s ∨ schedule ν D s t y Q i = amplitude ν t := by
  have hm : min (amplitude ν s) (amplitude ν t) = amplitude ν s ∨
      min (amplitude ν s) (amplitude ν t) = amplitude ν t :=
    min_choice _ _
  have hx : max (amplitude ν s) (amplitude ν t) = amplitude ν s ∨
      max (amplitude ν s) (amplitude ν t) = amplitude ν t :=
    max_choice _ _
  unfold schedule level
  split <;> split <;> first | exact hm | exact hx

theorem upgrade (ν : CriticalState) (hs : 0 < (s:ℝ)) (ht : 0 < (t:ℝ))
    (Q : Finset (Label D t y)) :
    Upgrade D (translate y (box t)) (schedule ν D s t y Q)
      (schedule ν D s t y (insert (origin D t y) Q)) := by
  constructor
  · intro i _
    rcases schedule_apply (s := s) ν Q i with h | h
    · exact (amplitude_pos ν hs).le.trans_eq h.symm
    · exact (amplitude_pos ν ht).le.trans_eq h.symm
  · intro i hi
    let j : ↥D := ⟨i,hi⟩
    unfold schedule
    rw [level_apply _ _ _ _ j, level_apply _ _ _ _ j]
    by_cases h : label D t y j ∈ Q
    · simp [h]
    simp only [h, ite_false, Finset.mem_insert, or_false]
    split
    · exact (min_le_left ..).trans (le_max_left ..)
    exact le_rfl
  · intro i hi h
    let j : ↥D := ⟨i,hi⟩
    have hj : label D t y j ≠ origin D t y := by
      intro he
      have hc := center_label D t y (by exact_mod_cast ht) j
      rw [he] at hc
      have hh := UniqueCFT.Report.Seam.cell_radius hc
      change 2 * latticeRadius (i-y-t • (0 : Site)) ≤ t at hh
      rw [smul_zero, sub_zero] at hh
      exact h (mem_translate.mpr (mem_box_iff_latticeRadius_le.mpr (by omega)))
    unfold schedule
    rw [level_apply _ _ _ _ j, level_apply _ _ _ _ j]
    simp [hj]

theorem dose_upper (ν : CriticalState) (hs : 0 < (s:ℝ)) (hst : (s:ℝ) ≤ t)
    (ht : (t:ℝ) ≤ 3*s) (Q : Finset (Label D t y)) (i : Site) :
    (schedule ν D s t y Q i)^2 ≤ 27 / varianceScale ν t := by
  rcases schedule_apply (s := s) ν Q i with h | h
  · rw [h]
    simpa only [show (3:ℝ)^3 = 27 by norm_num] using amplitude_le ν hs hst ht
  rw [h, amplitude_sq ν (hs.trans_le hst)]
  exact div_le_div_of_nonneg_right (by norm_num) (varianceScale_pos ν (hs.trans_le hst)).le

theorem dose_lower (ν : CriticalState) :
    ∃ c : ℝ, 0 < c ∧ ∀ s t : ℕ, 1 ≤ (s:ℝ) → (s:ℝ) ≤ t →
      ∀ (D : Finset Site) (y : Site) (Q : Finset (Label D t y)) (i : Site),
        c ≤ varianceScale ν t * (schedule ν D s t y Q i)^2 := by
  obtain ⟨γ,A,_,hγ,hA,h⟩ := varianceScale_ratio ν
  refine ⟨min 1 (1/A), lt_min one_pos (by positivity), ?_⟩
  intro s t hs hst D y Q i
  have hs' := zero_lt_one.trans_le hs
  have ht' := hs'.trans_le hst
  rcases schedule_apply (s := s) ν Q i with he | he
  · rw [he, amplitude_sq ν hs', ← div_eq_mul_one_div]
    refine (min_le_right ..).trans ((div_le_div_iff₀ hA (varianceScale_pos ν hs')).mpr ?_)
    rw [one_mul, mul_comm (varianceScale ν t)]
    refine (h _ _ hs hst).trans (mul_le_mul_of_nonneg_right ?_ (varianceScale_pos ν ht').le)
    exact mul_le_of_le_one_right hA.le (Real.rpow_le_one
      (div_nonneg hs'.le ht'.le) ((div_le_one ht').mpr hst) (by linarith))
  rw [he, amplitude_sq ν ht', ← div_eq_mul_one_div,
    div_self (varianceScale_pos ν ht').ne']
  exact min_le_left ..

end StressTensor.Local.Activate
end
