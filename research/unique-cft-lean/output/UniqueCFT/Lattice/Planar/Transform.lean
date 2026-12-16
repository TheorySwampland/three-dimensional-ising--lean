module

public import UniqueCFT.Lattice.Planar.Patch
public import UniqueCFT.Entropy.Planar.Rigid

/-! Stability of the class of admissible patches under bi-Lipschitz
changes of planar frame. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.Patch

open Set Coupling Narrow
open scoped NNReal

variable {K L : ℝ≥0} {f : ℂ ≃ₜ ℂ} {A : Set ℂ}

theorem cover_preimage (hf : LipschitzWith K f.symm) (ha : CurveCover (frontier A)) :
    CurveCover (frontier (f ⁻¹' A)) := by
  rw [← f.preimage_frontier]
  obtain ⟨γ, u, v, huv, hγ, hs⟩ := ha
  refine ⟨f.symm ∘ γ, u, v, huv, hf.comp_boundedVariationOn hγ, ?_⟩
  intro z hz
  obtain ⟨t, ht, he⟩ := hs hz
  exact ⟨t, ht, by simp [he]⟩

def pull (i : Patch) (hf : LipschitzWith K f.symm) : Patch where
  core := f ⁻¹' i.core
  window := f ⁻¹' i.window
  nonempty := by
    obtain ⟨z,hz⟩ := i.nonempty
    exact ⟨f.symm z, by simpa only [mem_preimage, f.apply_symm_apply] using hz⟩
  open_core := i.open_core.preimage f.continuous
  open_window := i.open_window.preimage f.continuous
  bounded := by
    rw [← f.image_symm]
    exact hf.isBounded_image i.bounded
  buffer := by rw [← f.preimage_closure]; exact preimage_mono i.buffer
  core_cover := cover_preimage hf i.core_cover
  window_cover := cover_preimage hf i.window_cover

theorem pull_window (i : Patch) (hf : LipschitzWith K f.symm) :
    closure (i.pull hf).window = f ⁻¹' closure i.window :=
  (f.preimage_closure _).symm

theorem pull_in (i : Patch) (hf : LipschitzWith K f.symm) :
    closure (i.pull hf).window ⊆ f ⁻¹' A ↔ closure i.window ⊆ A := by
  rw [pull_window]
  exact preimage_subset_preimage_iff (by rw [f.surjective.range_eq]; exact subset_univ _)

@[ext] theorem ext {i j : Patch} (hc : i.core = j.core) (hw : i.window = j.window) :
    i = j := by
  cases i
  cases j
  congr

theorem pull_inverse (i : Patch) (hf : LipschitzWith K f.symm) (hg : LipschitzWith L f) :
    (i.pull hf).pull (f := f.symm) hg = i := by
  ext z <;> simp [pull]

theorem pull_surjective (hf : LipschitzWith K f.symm) (hg : LipschitzWith L f) :
    Function.Surjective (fun i : Patch => i.pull hf) :=
  fun i => ⟨i.pull (f := f.symm) hg, pull_inverse (f := f.symm) i hg hf⟩

theorem planeMotion_lipschitz (a : Circle) (v : ℂ) :
    LipschitzWith 1 (planeMotion a v) ∧ LipschitzWith 1 (planeMotion a v).symm := by
  have hm : Isometry (planeMotion a v) := by
    apply Isometry.of_dist_eq
    intro z w
    change dist (rotation a z - v) (rotation a w - v) = dist z w
    rw [dist_sub_right, (rotation a).isometry.dist_eq]
  refine ⟨hm.lipschitzWith, Isometry.lipschitzWith ?_⟩
  intro z w
  rw [← hm (x1 := (planeMotion a v).symm z) (x2 := (planeMotion a v).symm w)]
  simp

end UniqueCFT.Entropy.Planar.Patch
end
