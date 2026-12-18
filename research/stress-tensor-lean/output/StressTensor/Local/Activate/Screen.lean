module

public import StressTensor.Local.Activate.Geometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The translated precision mask is screened uniformly in the update
order, at every polynomial order in the width-to-radius ratio. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Activate

open QFTModel.Ising3D StressTensor.Affine
open UniqueCFT.Overlap
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (translate mem_translate)

private theorem convert_loss {R t U C : ℝ} (hR : 0 < R) (ht : 0 < t)
    (hu : R ≤ 16 * U) (hc : 0 < C) (N : ℕ) :
    C * (U / t) ^ (-(N:ℝ)) ≤ (C * 16^N) * (t / R)^N := by
  have hU : 0 < U := by linarith
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← inv_pow, inv_div, mul_assoc C,
    ← mul_pow]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) hc.le
  rw [← mul_div_assoc, div_le_div_iff₀ hU hR]
  linarith only [mul_le_mul_of_nonneg_left hu ht.le]

theorem screened (ν : CriticalState) (N : ℕ) :
    ∃ (n : ℕ) (C : ℝ), 1 ≤ n ∧ 0 < C ∧
      ∀ {R c : ℝ} {s t : ℕ} {M L : ℝ}, Admissible n c R s t M L →
      ∀ y ∈ innerBox R, ∀ T : Finset Site, (∀ i ∈ T, R/2 < (latticeRadius i:ℝ)) →
      ∀ Q, Screen.Screened ν (outerBox R) (schedule ν (outerBox R) s t y Q)
        (translate y (box t)) T (C*((t:ℝ)/R)^N) := by
  obtain ⟨a,ha,hdose⟩ := dose_lower ν
  obtain ⟨n,C,hn,hC,h⟩ := Screen.exists_screened ν 8 (by decide) ha
    (by norm_num : (0:ℝ) < 27) (Nat.cast_nonneg (α := ℝ) N)
  refine ⟨n,C * 16^N,hn,by positivity,?_⟩
  intro R c s t M L hw y hy T hT Q
  obtain ⟨hs,hwidth,_,hreach,hreach'⟩ := widths hw (by exact_mod_cast hn)
  have hs' := zero_lt_one.trans_le hs
  have ht' := hs'.trans_le hw.ordered
  have hR := zero_lt_one.trans_le hw.radius
  have hn' : n ≤ t := by exact_mod_cast hw.large.trans hw.ordered
  have hd := hn'.trans hwidth
  have hr : t + 4 * width R ≤ reach R := by unfold reach; omega
  have hu (i : Site) (_ : i ∈ outerBox R) :
      varianceScale ν t * (schedule ν (outerBox R) s t y Q i)^2 ≤ 27 := by
    rw [mul_comm]
    exact (le_div_iff₀ (varianceScale_pos ν ht')).mp (dose_upper ν hs' hw.ordered hw.comparable Q i)
  have hl (i : Site) (_ : t+width R ≤ latticeRadius (i-y))
      (hi : latticeRadius (i-y)+width R ≤ reach R) (_ : ∀ j, i j % 2 = 0) :
      i ∈ outerBox R ∧ a ≤ varianceScale ν t * (schedule ν (outerBox R) s t y Q i)^2 :=
    ⟨near_mem hR.le hy hreach' (by omega), hdose s t hs hw.ordered _ _ Q i⟩
  obtain ⟨e, he, he', hd'⟩ := h (outerBox R) _ y t (reach R) (width R) t
    (hw.large.trans hw.ordered) hd hr le_rfl hu hl (translate y (box t)) T
    (fun _ hi => mem_box_iff_latticeRadius_le.mp (mem_translate.mp hi))
    (fun i hi => far hR.le hy hreach' (hT i hi))
  exact ⟨e, he, he'.mono (convert_loss hR ht' hreach hC N), hd'⟩

end StressTensor.Local.Activate
end
