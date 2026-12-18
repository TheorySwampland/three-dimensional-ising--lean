module

public import StressTensor.Ward.Window
public import StressTensor.Contact.Scale
import NonzeroQFT.AtlasUpperCubeGeometry
import UniqueCFT.Lattice.Overlap.Scale

/-! On every magnetic window of radius at least the detector width,
the white noise costs at most a fixed multiple of the critical spin
scale. The weights may be signed and may vanish at arbitrary sites. -/

@[expose] public section
noncomputable section
namespace StressTensor.Ward

open MeasureTheory QFTModel.Ising3D
open UniqueCFT.Overlap (varianceScale varianceScale_pos varianceScale_ratio)
open UniqueCFT.Report.Response (arm arm_pos arm_sq)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (box_card_cast)

variable {ν : CriticalState} {D : Finset Site} {s t k : ℕ} {B C : ℝ}

theorem detector_sq (ν : CriticalState) (D : Finset Site) (hs : 0 < s) (w : Site → ℝ) :
    ‖detector D (Affine.strength ν s) w‖ ^ 2 =
      ∑ x ∈ D, (w x)^2 * varianceScale ν s := by
  rw [EuclideanSpace.real_norm_sq_eq, ← Finset.sum_coe_sort D]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [detector_apply, Affine.strength, div_pow, UniqueCFT.Sharp.amplitude_sq ν
    (by exact_mod_cast hs), one_div, div_inv_eq_mul]

theorem variance_scale (ν : CriticalState) :
    ∃ C > 0, ∀ s t : ℕ, 0 < s → s ≤ t →
      varianceScale ν s ≤ C * ((t:ℝ)^3 * arm ν t ^ 2) := by
  obtain ⟨γ,C,_,hγ,hC,hv⟩ := varianceScale_ratio ν
  refine ⟨C,hC,fun s t hs hst => ?_⟩
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hst' : (s:ℝ) ≤ t := by exact_mod_cast hst
  have ht : 0 < (t:ℝ) := zero_lt_one.trans_le (hs'.trans hst')
  have he := Real.rpow_le_one (show 0 ≤ (s:ℝ)/t by positivity)
    ((div_le_one ht).mpr hst') (show (0:ℝ) ≤ 3 - 2 * γ by linarith)
  refine (hv s t hs' hst').trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  have heq : varianceScale ν t = (t:ℝ)^3 * arm ν t ^ 2 := by
    unfold varianceScale
    rw [Nat.floor_natCast, arm_sq ν t]
  rw [← heq]
  exact mul_le_of_le_one_left (varianceScale_pos ν ht).le he

theorem detector_scale (ν : CriticalState) :
    ∃ C > 0, ∀ s t : ℕ, 0 < s → s ≤ t → ∀ D : Finset Site, ∀ B : ℝ, 0 ≤ B →
      ∀ w : Site → ℝ, (∀ x ∈ D, |w x| ≤ B) → (∀ x ∈ D, x ∉ box t → w x = 0) →
        ‖detector D (Affine.strength ν s) w‖ ≤ C * (B * (t:ℝ)^3 * arm ν t) := by
  obtain ⟨C,hC,hv⟩ := variance_scale ν
  refine ⟨Real.sqrt (27*C), by positivity, fun s t hs hst D B hB w hw ho => ?_⟩
  have ht : (1:ℝ) ≤ t := by exact_mod_cast hs.trans_le hst
  have hq := arm_pos ν t
  have hcard : ((D ∩ box t).card : ℝ) ≤ 27 * (t:ℝ)^3 := by
    have hh : ((D ∩ box t).card : ℝ) ≤ (box t).card := by
      exact_mod_cast Finset.card_le_card Finset.inter_subset_right
    rw [show ((box t).card : ℝ) = (2 * (t:ℝ) + 1)^3 from box_card_cast t] at hh
    refine hh.trans ((pow_le_pow_left₀ (by positivity)
      (show 2 * (t:ℝ) + 1 ≤ 3 * t by linarith) 3).trans_eq ?_)
    ring
  apply le_of_sq_le_sq _ (by positivity)
  rw [detector_sq ν D hs, ← Finset.sum_subset
    (Finset.inter_subset_left (s₁ := D) (s₂ := box t)) (fun x hx he => by
      rw [ho x hx (fun h => he (Finset.mem_inter.mpr ⟨hx,h⟩)), zero_pow (by decide), zero_mul])]
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  have hsum := Finset.sum_le_sum (s := D ∩ box t) (fun x hx =>
    mul_le_mul (sq_le_sq.mpr ((hw x (Finset.mem_inter.mp hx).1).trans (le_abs_self B)))
      (hv s t hs hst) (varianceScale_pos ν hs').le (sq_nonneg B))
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  refine hsum.trans ((mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq ?_)
  rw [mul_pow (Real.sqrt _), Real.sq_sqrt (by positivity)]
  ring

end StressTensor.Ward
end
