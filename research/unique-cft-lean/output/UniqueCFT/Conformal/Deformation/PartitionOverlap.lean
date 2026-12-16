module

public import UniqueCFT.Conformal.Deformation.PartitionGrid
public import UniqueCFT.Conformal.Deformation.Patch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform overlap for arbitrary subsets of a dyadic patch grid. It
suffices to retain nine adjacent layers and a fixed box of integer
neighbors on each layer. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Deformation

open Tiling Finset

variable {N K : ℕ} {p q : Position} {x : Space} {w : ℝ} {z : Index}

theorem nearby_offset (hw : 0 < w) (hx : ‖x - center w z‖ ≤ w) :
    z - locate w x ∈ box 2 := by
  have h : x ∈ Window w 1 z := by
    intro i
    simpa only [Nat.cast_one, one_mul, Pi.sub_apply, Real.norm_eq_abs] using
      (norm_le_pi_norm (x - center w z) i).trans hx
  apply mem_box.mpr
  intro i
  have hi := locate_near hw h i
  simp only [Pi.sub_apply]
  omega

def nearbyPatches (N j : ℕ) (x : Space) : Finset Position :=
  ((Icc (j - 4) (j + 4)) ×ˢ box 2).image
    (fun v => (v.1, v.2 + locate (width N v.1) x))

theorem nearbyPatches_card (N j : ℕ) (x : Space) : #(nearbyPatches N j x) ≤ 576 := by
  refine card_image_le.trans ?_
  rw [card_product, Nat.card_Icc, card_box]
  have h : j + 4 + 1 - (j - 4) ≤ 9 := by omega
  exact Nat.mul_le_mul_right _ h

theorem mem_nearbyPatches (hN : 8 ≤ N) (hp : p ∈ grid N K) (hq : q ∈ grid N K)
    (hx : ‖x - patchCenter N p‖ ≤ 4 * width N p.1)
    (hy : ‖x - patchCenter N q‖ ≤ width N q.1) :
    q ∈ nearbyPatches N p.1 x := by
  have hw := width_pos (show 0 < N by omega) q.1
  have hy' : ‖x - patchCenter N q‖ ≤ 4 * width N q.1 := by linarith
  have h₁ := comparable_layer (patch_comparable hN hp hq hx hy')
  have h₂ := comparable_layer (patch_comparable hN hq hp hy' hx)
  refine mem_image.mpr ⟨(q.1, q.2 - locate (width N q.1) x), ?_, ?_⟩
  · exact mem_product.mpr ⟨mem_Icc.mpr ⟨by omega, h₂⟩, nearby_offset hw hy⟩
  · simp

/-- The derivative constant for every prefix, including the initial
empty set and the complete deformation. -/
def overlapBound : ℝ := 4608 * patchBound

theorem overlapBound_ge_one : 1 ≤ overlapBound := by
  unfold overlapBound
  linarith [patchBound_ge_one]

theorem grid_progress_bound (hN : 8 ≤ N) (hp : p ∈ grid N K)
    {s : Finset Position} (hs : s ⊆ grid N K)
    (hx : ‖x - patchCenter N p‖ ≤ 4 * width N p.1) :
    CutoffAt (width N p.1) overlapBound (progress (gridCutoff N) s) x := by
  have hn : 0 < N := by omega
  have hw := width_pos hn p.1
  have hm : ∀ i ∈ s, 0 ≤ gridCutoff N i x ∧ gridCutoff N i x ≤ 1 := fun _ _ => cutoff_mem _ _ _
  have hc : ∀ i ∈ s, ContDiff ℝ 1 (gridCutoff N i) := fun _ _ => cutoff_contDiff _ _
  refine ⟨progress_mem hm, (progress_contDiff hc).contDiffAt, (progress_derivative_le hc hm).trans ?_⟩
  let d := fun q => ‖fderiv ℝ (gridCutoff N q) x‖
  let a := s ∩ nearbyPatches N p.1 x
  have hsum : ∑ q ∈ s, d q = ∑ q ∈ a, d q := by
    symm
    apply sum_subset inter_subset_left
    intro q hq hnot
    have hy : width N q.1 ≤ ‖x - patchCenter N q‖ := by
      by_contra! h
      exact hnot (mem_inter.mpr ⟨hq, mem_nearbyPatches hN hp (hs hq) hx h.le⟩)
    simp only [d, gridCutoff, cutoff_derivative_zero (width_pos hn _) hy, norm_zero]
  have hb (q : Position) (hq : q ∈ a) : d q ≤ 8 * patchBound / width N p.1 := by
    have hw' := width_pos hn q.1
    by_cases h : width N q.1 ≤ ‖x - patchCenter N q‖
    · simp only [d, gridCutoff, cutoff_derivative_zero hw' h, norm_zero]
      exact div_nonneg (mul_nonneg (by norm_num) patchBound_pos.le) hw.le
    have hy : ‖x - patchCenter N q‖ ≤ 4 * width N q.1 := by linarith
    have ht := comparable_width (patch_comparable hN hp (hs (mem_inter.mp hq).1) hx hy) N
    refine (cutoff_derivative_le hw' _ _).trans ?_
    rw [div_le_div_iff₀ hw' hw]
    linarith only [mul_le_mul_of_nonneg_left ht patchBound_pos.le]
  have ha : (#a : ℝ) ≤ 576 := by
    exact_mod_cast (card_le_card inter_subset_right).trans (nearbyPatches_card N p.1 x)
  change ∑ q ∈ s, d q ≤ _
  rw [hsum]
  refine (sum_le_sum hb).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have hb' := patchBound_pos
  refine (mul_le_mul_of_nonneg_right ha (by positivity)).trans_eq ?_
  unfold overlapBound
  ring

end UniqueCFT.Observation.Deformation
end
