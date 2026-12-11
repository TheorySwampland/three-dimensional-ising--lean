module

public import NonGaussianQFT.Annulus.Basic
import NonGaussianQFT.Energy.TentCost
import NonzeroQFT.ContactKernel

/-! The translated tent is supported in a cube between radii `r` and `3r`
from the anchor. Moving the anchor and all observed sites together leaves
each count unchanged. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus

open Grid ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice

theorem radius_sites {x w : Site} {r : ℕ} (hw : w ∈ sites x r) :
    r ≤ latticeRadius (w - x) ∧ latticeRadius (w - x) ≤ 3 * r := by
  have hh : w - center x r ∈ box r := mem_translate.mp hw
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc, center, Pi.sub_apply, Pi.add_apply] at hh
  constructor
  · have h0 := hh 0
    rw [Pi.single_eq_same] at h0
    have hm : (w 0 - x 0).natAbs ≤ latticeRadius (w - x) :=
      Finset.le_sup (f := fun j => ((w - x) j).natAbs) (Finset.mem_univ _)
    omega
  · refine Finset.sup_le fun i _ => ?_
    have hi := hh i
    rw [Pi.sub_apply]
    by_cases he : i = 0
    · subst i
      rw [Pi.single_eq_same] at hi
      omega
    · rw [Pi.single_eq_of_ne he] at hi
      omega

theorem center_translate (z x : Site) (r : ℕ) : center (x + z) r = center x r + z := by
  unfold center
  ac_rfl

theorem sites_translate (z x : Site) (r : ℕ) :
    sites (x + z) r = translate z (sites x r) := by
  rw [sites, sites, translate_translate, center_translate]

theorem weight_translate (ν : CriticalState) (z x : Site) (r : ℕ) (w : Site) :
    weight ν (x + z) r (w + z) = weight ν x r w := by
  rw [weight, center_translate, add_sub_add_right_eq_sub, weight]

theorem count_translate (ν : CriticalState) (z x : Site) (r : ℕ) (K : Finset Site) :
    count ν (x + z) r (translate z K) = count ν x r K := by
  simp only [count, translate, Finset.sum_map, Equiv.toEmbedding_apply, Equiv.coe_addRight,
    weight_translate]

theorem score_translate (ν : CriticalState) (z x : Site) (r : ℕ) (K : Finset Site) :
    score ν (x + z) r (translate z K) = score ν x r K := by
  rw [score, count_translate, score]

theorem prefixScore_translate (ν : CriticalState) (d t N k : ℕ) (z x : Site) (K : Finset Site) :
    prefixScore ν d t N k (x + z) (translate z K) = prefixScore ν d t N k x K := by
  simp only [prefixScore, score_translate]

theorem sites_card_le (x : Site) (r : ℕ) (hr : 0 < r) :
    ((sites x r).card : ℝ) ≤ 27 * (r : ℝ)^3 := by
  rw [sites, translate, Finset.card_map]
  have h := card_box_mul_le 1 r hr
  norm_num at h
  exact h

/-- The total tent weight is the translated tent sum divided by its
susceptibility normalization. -/
theorem sum_weight_eq (ν : CriticalState) (x : Site) (r : ℕ) :
    (∑ w ∈ sites x r, weight ν x r w) = (∑ w ∈ box r, tent r w) / boxSusceptibility ν r := by
  simp only [sites, translate, weight, Finset.sum_map, Equiv.toEmbedding_apply,
    Equiv.coe_addRight, add_sub_cancel_right, Finset.sum_div]

theorem weight_sum_lower (ν : CriticalState) (x : Site) (r : ℕ) (hr : 0 < r) :
    (r : ℝ)^3 / 64 / boxSusceptibility ν r ≤ ∑ w ∈ sites x r, weight ν x r w := by
  rw [sum_weight_eq]
  refine div_le_div_of_nonneg_right ((dot_tent_lower r hr).trans ?_) (ν.boxSusceptibility_pos r).le
  rw [dot_eq]
  calc
    _ ≤ ∑ w ∈ (tent r).support, tent r w := Finset.sum_le_sum fun w _ =>
      mul_le_of_le_one_right (tent_nonneg _ _) (tent_le_one _ _)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (support_tent_subset r)
      fun _ _ _ => tent_nonneg _ _

theorem weight_le_inv (ν : CriticalState) (x : Site) (r : ℕ) (w : Site) :
    weight ν x r w ≤ (boxSusceptibility ν r)⁻¹ := by
  rw [weight, ← one_div]
  exact div_le_div_of_nonneg_right (tent_le_one _ _) (ν.boxSusceptibility_pos r).le

theorem exists_weight_sum_le (ν : CriticalState) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Site) (r : ℕ), 0 < r →
      (∑ w ∈ sites x r, weight ν x r w) ≤ C * (r : ℝ)^3 / boxSusceptibility ν r := by
  refine ⟨27, by norm_num, ?_⟩
  intro x r hr
  calc
    _ ≤ ∑ _w ∈ sites x r, (boxSusceptibility ν r)⁻¹ :=
      Finset.sum_le_sum fun w _ => weight_le_inv ν x r w
    _ = ((sites x r).card : ℝ) / boxSusceptibility ν r := by simp [div_eq_mul_inv]
    _ ≤ _ := div_le_div_of_nonneg_right (sites_card_le x r hr) (ν.boxSusceptibility_pos _).le

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus
end
