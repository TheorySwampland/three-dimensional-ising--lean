module

public import UniqueCFT.Entropy.Half.Layer
public import UniqueCFT.Entropy.Half.Guard
public import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith

/-! Covering one side of a pair with finitely many possible tips.
The number of disks is logarithmic in the total size. No separation
is imposed on the innermost, microscopic pieces. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Half

open Finset

variable {ι : Type*}

/-- Every point of A chooses a tip. Its distance from B dominates
the distance to that tip. -/
def Tipped (p : ι → ℂ) (A B : Finset ι) (T : Finset ℂ) (L : ℝ) : Prop :=
  ∀ i ∈ A, ∃ t ∈ T, ‖p i - t‖ ≤ 8 * L ∧
    ∀ j ∈ B, ‖p i - t‖ ≤ 32 * ‖p i - p j‖

def disks (T F : Finset ℂ) (d L : ℝ) : Finset Disk := by
  classical
  exact (T ×ˢ (range (levels L) ×ˢ F)).image fun z =>
    (z.1 + (scale d z.2.1 : ℂ) * z.2.2, scale d z.2.1)

def usable (p : ι → ℂ) (B : Finset ι) (T F : Finset ℂ) (d L : ℝ) : Finset Disk :=
  (disks T F d L).filter fun z => ∀ j ∈ B, 4 * z.2 ≤ ‖p j - z.1‖

variable {p : ι → ℂ} {A B U : Finset ι} {T F : Finset ℂ} {d L : ℝ}

theorem usable_size :
    (usable p B T F d L).card ≤ T.card * (levels L * F.card) := by
  unfold usable disks
  exact (card_filter_le _ _).trans (card_image_le.trans_eq (by simp))

theorem usable_large (hd : 1 ≤ d) (z : Disk) (hz : z ∈ usable p B T F d L) : d ≤ z.2 := by
  classical
  obtain ⟨w,_,hw⟩ := mem_image.mp (mem_filter.mp hz).1
  rw [← hw]
  exact scale_ge hd _

theorem usable_far (z : Disk) (hz : z ∈ usable p B T F d L) :
    ∀ j ∈ B, 4 * z.2 ≤ ‖p j - z.1‖ := (mem_filter.mp hz).2

theorem Tipped.cover [DecidableEq ι] (h : Tipped p A B T L) (hF : Mesh F) (hd : 1 ≤ d) (hL : 0 < L)
    {i : ι} (hi : i ∈ A \ records p U A (usable p B T F d L)) :
    ∃ t ∈ T, ‖p i - t‖ < 256 * d := by
  classical
  obtain ⟨ha, hn⟩ := mem_sdiff.mp hi
  obtain ⟨t,ht,hu,hb⟩ := h i ha
  refine ⟨t,ht,?_⟩
  by_contra! he
  obtain ⟨k,hk,h₁,h₂⟩ := layer hL hd he hu
  have hr := (zero_lt_one.trans_le hd).trans_le (scale_ge hd k)
  obtain ⟨w,hw,hx⟩ := hF.approximate hr h₂
  let z : Disk := (t + (scale d k : ℂ) * w, scale d k)
  apply hn
  apply recorded ha (z := z) _ hx
  apply mem_filter.mpr
  refine ⟨mem_image.mpr ⟨(t,k,w), mem_product.mpr ⟨ht,mem_product.mpr
    ⟨mem_range.mpr hk,hw⟩⟩,rfl⟩,?_⟩
  intro j hj
  have ht' := dist_triangle_right (p i) (p j) z.1
  simp only [dist_eq_norm] at ht'
  change ‖p i - z.1‖ ≤ z.2 at hx
  change 256 * z.2 ≤ ‖p i - t‖ at h₁
  change 0 < z.2 at hr
  linarith only [hb j hj, ht', hx, h₁, hr]

end UniqueCFT.Entropy.Half
end
