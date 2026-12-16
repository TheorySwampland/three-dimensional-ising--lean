module

public import IsingI.Interior.Definition
import IsingI.Interior.Double
import NonGaussianQFT.Sliding.Actual
import NonGaussianQFT.Scale.Ratio
import NonGaussianQFT.Mirror.MMS

/-! Uniform interior comparison at all scales. The image estimate controls
the loss in a large finite cube by half of the full correlation. -/

@[expose] public section
noncomputable section
namespace IsingI

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice
open BoxHit

namespace Interior

/-- A twelvefold dilation still gives a uniform full-lattice lower bound
at the original susceptibility density. -/
theorem density_le_correlation (ν : CriticalState) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℕ, 0 < s → ∀ u : Site, latticeRadius u ≤ 12 * s →
      density ν s ≤ C * spinCorrelation ν u := by
  obtain ⟨K, hK, h⟩ :=
    ν.hasEnergyBound.exists_susceptibility_le_spinCorrelation ν.selectionMMS
  refine ⟨12 ^ 3 * K, by positivity, ?_⟩
  intro s hs u hu
  have hsub : box s ⊆ box (12 * s) := fun _ hz => mem_box_iff_latticeRadius_le.mpr
    ((mem_box_iff_latticeRadius_le.mp hz).trans (by omega))
  rw [density, div_le_iff₀ (by positivity)]
  calc
    _ ≤ boxSusceptibility ν (12 * s) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ => ν.spinCorrelation_nonneg z
    _ ≤ K * ((12 * s : ℕ) : ℝ) ^ 3 * spinCorrelation ν u :=
      h _ (by omega) _ (mem_box_iff_latticeRadius_le.mpr hu)
    _ = _ := by push_cast; ring

private theorem radius_sub {x y : Site} {r : ℕ}
    (hx : latticeRadius x ≤ 6 * r) (hy : latticeRadius y ≤ 6 * r) :
    latticeRadius (y - x) ≤ 12 * r := by
  refine Finset.sup_le fun i _ => ?_
  have h₁ := coord_le x i
  have h₂ := coord_le y i
  rw [Pi.sub_apply]
  omega

/-- Choose one enlargement so that all six faces together, over every
dyadic scale, cost at most half the full-lattice correlation. -/
theorem free_box_lower (ν : CriticalState) :
    ∃ L : ℕ, 12 ≤ L ∧ ∀ r : ℕ, 0 < r → ∀ x y : Site,
      latticeRadius x ≤ 6 * r → latticeRadius y ≤ 6 * r →
      spinCorrelation ν (y - x) ≤ 2 * G (box (L * r)) x y := by
  obtain ⟨K, hK, hout⟩ :=
    ν.selectionMMS.exists_spinCorrelation_outer ν.selectionSlidingInfrared
  obtain ⟨C, hC, hin⟩ := density_le_correlation ν
  obtain ⟨L, hL⟩ := exists_nat_ge (max 12 (24 * K * C))
  have hl : 12 ≤ L := by exact_mod_cast (le_max_left _ _).trans hL
  have hLC := (le_max_right _ _).trans hL
  refine ⟨L, hl, ?_⟩
  intro r hr x y hx hy
  have hR : 12 * r ≤ L * r := Nat.mul_le_mul_right r hl
  have hR' : 0 < L * r := by omega
  have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have hp := density_pos ν hr
  have hq := ν.spinCorrelation_nonneg (y - x)
  let A := K * density ν r * r
  have hA : 0 ≤ A := by unfold A; positivity
  have hbound (u : Site) (hu : L * r ≤ latticeRadius u) :
      (latticeRadius u : ℝ) * spinCorrelation ν u ≤ A := by
    refine (hout r hr u (by omega)).trans_eq ?_
    unfold A density
    field_simp
  have hloss := loss_bound (x := x) (y := y) ν hR' (by omega) (by omega) hA hbound
  have hsmall : 12 * A / ((L * r : ℕ) : ℝ) ≤ spinCorrelation ν (y - x) / 2 := by
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hR') (by norm_num : (0 : ℝ) < 2), Nat.cast_mul]
    calc
      _ = 24 * K * density ν r * (r : ℝ) := by unfold A; ring
      _ ≤ 24 * K * (C * spinCorrelation ν (y - x)) * (r : ℝ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hin r hr _ (radius_sub hx hy)) (by positivity)) hr'.le
      _ = spinCorrelation ν (y - x) * (24 * K * C * r) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hLC hr'.le) hq
  linarith only [hloss, hsmall]

end Interior

/-- Inside an intact cube, arbitrary deletions outside the cube preserve
a fixed positive fraction of the full-lattice density at every scale
covering the separation. -/
theorem interior_lower (ν : CriticalState) :
    ∃ (L : ℕ) (c : ℝ), 8 ≤ L ∧ 0 < c ∧ InteriorLower ν L c := by
  obtain ⟨C, hC, hden⟩ := Interior.density_le_correlation ν
  obtain ⟨L, hL, hbox⟩ := Interior.free_box_lower ν
  refine ⟨L, (2 * C)⁻¹, by omega, by positivity, ?_⟩
  intro T o r hr hT z hz w hw s hs hd
  have h := hbox r hr (z - o) (w - o)
    (mem_box_iff_latticeRadius_le.mp (mem_translate.mp hz))
    (mem_box_iff_latticeRadius_le.mp (mem_translate.mp hw))
  rw [sub_sub_sub_cancel_right] at h
  refine le_trans ?_ (G_mono hT z w)
  rw [G_translate_sub, inv_mul_le_iff₀ (by positivity)]
  exact (hden s hs _ hd).trans
    ((mul_le_mul_of_nonneg_left h hC.le).trans_eq (by ring))

end IsingI
end
