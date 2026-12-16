module

public import UniqueCFT.Conformal.Deformation.PartitionCost
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! Control at every point of a cumulative stage, including outside the
support of the current change. Near any active tile we use its scale.
Where all cutoffs vanish the derivative of their nonnegative blend
vanishes as well. This avoids multiplying the largest radius by the
inverse width of the core. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Deformation

open Tiling Metric Set

/-- Bounds at one physical point. -/
structure RegularStageAt (z b c : Space) (φ : Space → ℝ) (x : Space) : Prop where
  smooth : ContDiffAt ℝ 1 (patchMap z b c φ) x
  derivative : ‖fderiv ℝ (patchMap z b c φ) x - ContinuousLinearMap.id ℝ Space‖ ≤ 1/2
  magnetic : ∀ Δ : ℝ, ContDiffAt ℝ 1 (patchWeight Δ z b c φ) x
  weight : ∀ {Δ : ℝ}, 0 ≤ Δ → Δ ≤ 1 →
    0 < patchWeight Δ z b c φ x ∧ patchWeight Δ z b c φ x ≤ 2

/-- Uniform control on a closed working box. -/
def RegularStage (R : ℝ) (z b c : Space) (φ : Space → ℝ) : Prop :=
  ∀ x, ‖x - z‖ ≤ R → RegularStageAt z b c φ x

variable {N K j : ℕ} {r R h : ℝ} {z b c x y : Space} {φ : Space → ℝ}

/-- A single layer controls the cutoff and the radius simultaneously.
At points with zero cutoff, the outer radius always works. -/
theorem stage_layer (hN : 8 ≤ N) (hr : 0 < r) (t : ℕ)
    (hx : ‖x - z‖ ≤ 3 * r * 2 ^ K) :
    ∃ j ≤ K + 1, ‖x - z‖ ≤ 3 * r * patchRadius j ∧
      CutoffAt (r * width N j) overlapBound (stage N K r z t) x := by
  have hN' : 0 < N := by omega
  by_cases he : stage N K r z t x = 0
  · refine ⟨K + 1, le_rfl, by simpa only [patchRadius, Nat.add_sub_cancel] using hx,
      stage_mem _ _ _ _ _ _, (stage_contDiff _ _ _ _ _).contDiffAt, ?_⟩
    have hd : fderiv ℝ (stage N K r z t) x = 0 := by
      apply IsLocalMin.fderiv_eq_zero
      exact Filter.Eventually.of_forall fun y => he.le.trans (stage_mem _ _ _ _ _ y).1
    rw [hd, norm_zero]
    exact div_nonneg (zero_le_one.trans overlapBound_ge_one) (mul_pos hr (width_pos hN' _)).le
  have ha : ∃ p ∈ patchPrefix N K t, gridCutoff N p (r⁻¹ • (x - z)) ≠ 0 := by
    by_contra! hn
    apply he
    rw [stage, progress, Finset.prod_eq_one (fun p hp => by rw [hn p hp, sub_zero]), sub_self]
  obtain ⟨p, hp, hn⟩ := ha
  have hp' := patchPrefix_subset N K t hp
  have hw := width_pos hN' p.1
  have hd : ‖r⁻¹ • (x - z) - patchCenter N p‖ < width N p.1 :=
    lt_of_not_ge fun hh => hn (cutoff_zero hw hh)
  have hy : ‖x - (z + r • patchCenter N p)‖ ≤ 4 * (r * width N p.1) := by
    have ha : x - (z + r • patchCenter N p) =
        r • (r⁻¹ • (x - z) - patchCenter N p) := by
      rw [smul_sub, smul_inv_smul₀ hr.ne', ← sub_sub]
    rw [ha, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    linarith only [mul_lt_mul_of_pos_left hd hr, mul_pos hr hw]
  exact ⟨p.1, (mem_grid.mp hp').1.trans (Nat.le_succ _),
    stage_radius hN hr hp' hy, stage_cutoff hN hr hp' hy t⟩

private theorem layerSize_pos (hN : 0 < N) (j : ℕ) : 0 < layerSize N j := by
  unfold layerSize
  cases j with
  | zero => rw [card_layer_zero]; positivity
  | succ i => rw [card_layer_succ]; positivity

theorem regularStage (hN : 8 ≤ N) (hr : 0 < r) (hh : 0 ≤ h) (z : Space) (t : ℕ)
    (hb : ‖b‖ ≤ 2 * h) (hc : ‖c‖ ≤ 2 * h)
    (hs : 40000 * overlapBound * (N * r * 2 ^ K * h) < 1) :
    RegularStage (3 * r * 2 ^ K) z b c (stage N K r z t) := by
  intro x hx
  obtain ⟨j, hj, hR, hd⟩ := stage_layer hN hr t hx
  have hB := zero_lt_one.trans_le overlapBound_ge_one
  have hs' : 40000 * overlapBound * (N * r * patchRadius j * h) < 1 := by
    refine lt_of_le_of_lt ?_ hs
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ hh
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact pow_le_pow_right₀ (by norm_num) (by omega : j - 1 ≤ K)
  obtain ⟨_, _, _, hu⟩ := stage_step_of_small hN hr hh z hj
    (layerSize_pos (by omega) j) hb hc hs'
  exact ⟨patchMap_contDiffAt hu.scale hR hd,
    (patchMap_fderiv_id_le hu.scale hR hd).trans hu.small.le,
    patchWeight_contDiffAt hu.scale hR hd, patchWeight_range hu.scale hR hd⟩

namespace RegularStage

variable (u : RegularStage R z b c φ)
include u

theorem near_id (hx : ‖x - z‖ ≤ R) (hy : ‖y - z‖ ≤ R) :
    ‖patchMap z b c φ x - patchMap z b c φ y - (x-y)‖ ≤ (1/2 : ℝ) * ‖x-y‖ := by
  have hh (v : Space) (hv : v ∈ closedBall z R) := u v (by
    simpa only [mem_closedBall, dist_eq_norm] using hv)
  exact (convex_closedBall z R).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f := patchMap z b c φ) (f' := fderiv ℝ (patchMap z b c φ))
    (φ := ContinuousLinearMap.id ℝ Space) (C := 1/2) (x := y) (y := x)
    (fun v hv => ((hh v hv).smooth.differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt)
    (fun v hv => (hh v hv).derivative)
    (by rwa [mem_closedBall, dist_eq_norm]) (by rwa [mem_closedBall, dist_eq_norm])

theorem upper (hx : ‖x - z‖ ≤ R) (hy : ‖y - z‖ ≤ R) :
    ‖patchMap z b c φ x - patchMap z b c φ y‖ ≤ 2 * ‖x - y‖ := by
  have ha := norm_sub_le (patchMap z b c φ x - patchMap z b c φ y - (x-y)) (-(x-y))
  rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at ha
  linarith only [ha, u.near_id hx hy, norm_nonneg (x-y)]

theorem lower (hx : ‖x - z‖ ≤ R) (hy : ‖y - z‖ ≤ R) :
    ‖x - y‖ ≤ 2 * ‖patchMap z b c φ x - patchMap z b c φ y‖ := by
  have ha := norm_sub_le (patchMap z b c φ x - patchMap z b c φ y)
    (patchMap z b c φ x - patchMap z b c φ y - (x-y))
  rw [sub_sub_cancel] at ha
  linarith only [ha, u.near_id hx hy]

theorem injOn : InjOn (patchMap z b c φ) (closedBall z R) := by
  intro x hx y hy he
  simp only [mem_closedBall, dist_eq_norm] at hx hy
  have hh := u.lower hx hy
  rw [he, sub_self, norm_zero, mul_zero] at hh
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hh)

theorem map_le (hx : ‖x - z‖ ≤ R) : ‖patchMap z b c φ x - z‖ ≤ 2 * ‖x - z‖ := by
  have hz : ‖z - z‖ ≤ R := by simpa using (norm_nonneg _).trans hx
  have he : patchMap z b c φ z = z := by
    simp [patchMap, centeredMap, specialMap, sqLength]
  simpa only [he] using u.upper hx hz

end RegularStage
end UniqueCFT.Observation.Deformation
end
