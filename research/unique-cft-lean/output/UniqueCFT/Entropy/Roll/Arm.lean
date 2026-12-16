module

public import UniqueCFT.Entropy.Roll.Direction
public import UniqueCFT.Entropy.Inner.Charge
import Mathlib.Tactic.LinearCombination

/-! At each admissible orientation the rotated guard lies inside a
short straight arm. Only sites outside the instantaneous disk need
to be covered. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Roll.Guard

open UniqueCFT.Entropy.Sweep.Inner Geometry.Collar.Band Geometry.Roll Set Real Metric
open MeasureTheory Filter

variable {S : Finset Site → ℝ} {M s r t η δ v φ : ℝ} {P : Set ℂ} {z w : ℂ}

theorem short_tube (hs : 0 < s) (hd : 0 < δ) (hv : 0 < v) (hl : v ≤ δ)
    (he : r^2 - s^2 ≤ δ*v*s^2/2) {R : ℝ} (hr : s ≤ R)
    (hh : ‖w‖ < r) (hw : w.re ≤ -(δ*‖w‖)) : w ∈ tube R (-(v*R)) 0 := by
  have hp := hs.trans_le hr
  have hq := mul_pos hv hp
  apply (mem_tube_iff_exists (neg_nonpos.mpr hq.le)).mpr
  rcases lt_or_ge ‖w‖ R with hm | hm
  · exact ⟨0, ⟨neg_nonpos.mpr hq.le,le_rfl⟩, by simpa using hm⟩
  refine ⟨-(v*R), ⟨le_rfl,neg_nonpos.mpr hq.le⟩, ?_⟩
  have hx : w.re ≤ -(δ*R) := hw.trans (neg_le_neg (mul_le_mul_of_nonneg_left hm hd.le))
  have hu : ‖w - ((-(v*R):ℝ) : ℂ)‖^2 = ‖w‖^2 + 2*v*R*w.re + (v*R)^2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply,
      Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hy := pow_le_pow_left₀ hs.le hr 2
  have ht := (sq_lt_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hh.le)).mpr hh
  rw [← sq_lt_sq₀ (norm_nonneg _) hp.le, hu]
  linarith only [ht, he, hy, mul_le_mul_of_nonneg_left hy (mul_pos hd hv).le,
    mul_le_mul_of_nonneg_left hx hq.le, mul_le_mul_of_nonneg_right hl
      (mul_nonneg hv.le (sq_nonneg R)), mul_pos (mul_pos hd hv) (sq_pos_of_pos hp)]

theorem rotated_position (q a : Circle) (z : ℂ) (j : Site) :
    position (rootSample (q*a) (rotation q z)) j = rotation q (position (rootSample a z) j) := by
  rw [position_rootSample, position_rootSample, turn_concat, map_add]

theorem rotated_disk (q a : Circle) (z : ℂ) :
    sites (rootSample (q*a) (rotation q z)) (ball 0 ‖z‖) =
      sites (rootSample a z) (ball 0 ‖z‖) := by
  ext j
  rw [mem_sites isBounded_ball, mem_sites isBounded_ball, rotated_position]
  simp only [mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map]

theorem loss_rotated (h : Submodular S) (hm : SiteBound S M) (hp : Window P) (q : Circle)
    (hz : 0 < ‖z‖) (hv : 0 ≤ v) (hφ : φ ∈ Ioo 0 π)
    (hq : rotation q z = capPoint ‖z‖ 0 φ)
    (hw : ∀ w ∈ P, rotation q w ∈ tube ‖z‖ (-(v*‖z‖)) 0) :
    loss S P z ≤ capDrop S ‖z‖ v φ := by
  let R := ‖z‖
  let L := Sweep.wing R (-(v*R)) 0
  have hd := probeDensity_wing (S := S) hm hz (le_refl (0:ℝ)) hv hφ
  rw [zero_mul, zero_add, capDrop_zero S hz hφ, sub_zero] at hd
  rw [← hd, loss, probeDensity]
  change _ ≤ ∫ a, rootedGain S L R a (capPoint R 0 φ) ∂orientation
  rw [← integral_mul_left_eq_self (fun a => rootedGain S L R a (capPoint R 0 φ)) q]
  have hi : Integrable (fun a => rootedGain S L R (q*a) (capPoint R 0 φ)) orientation := by
    have hx := (measurable_rootedGain S (Sweep.window_wing R (-(v*R)) 0) R).comp
      ((measurable_id'.const_mul q).prodMk (measurable_const (a := capPoint R 0 φ)))
    apply Integrable.of_bound hx.aestronglyMeasurable (2*M)
    filter_upwards with a
    rw [Real.norm_eq_abs]
    exact siteGain_abs hm _ _ _
  apply integral_mono (cost_integrable hm hp z) hi
  intro a
  change costAt S P a z ≤ rootedGain S (Sweep.wing ‖z‖ (-(v*‖z‖)) 0)
    ‖z‖ (q*a) (capPoint ‖z‖ 0 φ)
  rw [costAt, rootedGain, capTime_capPoint hz.le _ (Ioo_subset_Icc_self hφ),
    tube_singleton, Complex.ofReal_zero, ← hq, rotated_disk,
    siteGain_eq, siteGain_eq]
  apply sub_le_sub le_rfl
  apply h.increment_antitone
  · apply Finset.union_subset Finset.subset_union_left
    intro j hj
    rw [mem_sites hp.bounded] at hj
    have he := hw _ hj
    rw [← rotated_position] at he
    rw [← rotated_disk q a, ← sites_union isBounded_ball (Sweep.window_wing _ _ _).bounded,
      mem_sites (isBounded_ball.union (Sweep.window_wing _ _ _).bounded)]
    by_cases hh : position (rootSample (q*a) (rotation q z)) j ∈ ball 0 ‖z‖
    · exact Or.inl hh
    exact Or.inr ⟨he, hh⟩
  rw [Finset.mem_union, mem_sites isBounded_ball, mem_sites (Sweep.window_wing _ _ _).bounded,
    position_rootSample, position_rootSample, map_zero, map_zero, map_zero,
    zero_add, zero_add, hq, mem_ball, dist_zero_right, lt_self_iff_false, false_or]
  exact capPoint_notMem_left hz le_rfl (mul_nonneg hv hz.le) hφ

end UniqueCFT.Entropy.Sweep.Roll.Guard
end
