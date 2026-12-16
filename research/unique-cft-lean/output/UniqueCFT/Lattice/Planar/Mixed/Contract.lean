module

public import UniqueCFT.Lattice.Planar.Mixed.ScaleSample
public import UniqueCFT.Lattice.Planar.Mixed.Net
import Mathlib.Tactic.Linarith

/-! The contractions involved in mixed duality need not push the
whole classical boundary strictly inwards. Only the opposite
quantum region has to separate from the original one. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar

open Coupling Set Filter
open scoped Topology NNReal

def MixedInset (U V : Set ℂ) (c : ℂ) : Prop :=
  ∀ᶠ r : ℝ in 𝓝[<] 1,
    U ⊆ (fun z => r • z - (r-1) • c) ⁻¹' U ∧
    (fun z => r • z - (r-1) • c) ⁻¹' V ⊆ V ∧
    Disjoint (closure U) ((fun z => r • z - (r-1) • c) ⁻¹' closure V)

namespace MixedInset

variable {U V : Set ℂ} {c : ℂ} {s t r : ℝ}

def shrink (c : ℂ) (r : ℝ) (z : ℂ) := r • z - (r-1) • c

def homeo (c : ℂ) (hr : 0 < r) : ℂ ≃ₜ ℂ :=
  (ScaleSample.plane hr).toHomeomorph.trans (Homeomorph.subRight ((r-1) • c))

theorem lipschitz (c : ℂ) (hr : 0 < r) : ∃ K : ℝ≥0, LipschitzWith K (homeo c hr).symm := by
  have hi : Isometry (fun z : ℂ => z + (r-1) • c) :=
    Isometry.of_dist_eq fun _ _ => dist_add_right _ _ _
  exact ⟨_,(ScaleSample.plane hr).symm.lipschitzWith.comp hi.lipschitzWith⟩

theorem preimage_bounded (hb : Bornology.IsBounded U) (c : ℂ) (hr : 0 < r) :
    Bornology.IsBounded (shrink c r ⁻¹' U) := by
  obtain ⟨K,hk⟩ := lipschitz c hr
  change Bornology.IsBounded (homeo c hr ⁻¹' U)
  rw [← (homeo c hr).image_symm]
  exact hk.isBounded_image hb

theorem preimage_closure (U : Set ℂ) (c : ℂ) (hr : 0 < r) :
    closure (shrink c r ⁻¹' U) = shrink c r ⁻¹' closure U :=
  ((homeo c hr).preimage_closure U).symm

theorem compose (c : ℂ) (ht : 0 < s) (t : ℝ) :
    shrink c (t / s) ∘ shrink c s = shrink c t := by
  funext z
  simp only [shrink,Function.comp_apply,smul_sub,smul_smul,div_mul_cancel₀ _ ht.ne',
    sub_sub,← add_smul]
  congr 2
  field_simp
  ring

theorem family (hi : MixedInset U V c) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧
      ∀ s ∈ Icc a 1, ∀ t ∈ Icc a 1, t < s →
        shrink c s ⁻¹' U ⊆ shrink c t ⁻¹' U ∧
        shrink c t ⁻¹' V ⊆ shrink c s ⁻¹' V ∧
        Disjoint (closure (shrink c s ⁻¹' U)) (closure (shrink c t ⁻¹' V)) := by
  obtain ⟨d,hd,hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hi
  obtain ⟨a,ha,h₁⟩ := exists_between (max_lt (show (0:ℝ) < 1 by norm_num) hd)
  obtain ⟨ha,he⟩ := max_lt_iff.mp ha
  refine ⟨a,ha,h₁,?_⟩
  intro s hs t ht hts
  have hs' := ha.trans_le hs.1
  have ht' := ha.trans_le ht.1
  have hratio : t / s ∈ Ioo d 1 :=
    ⟨(he.trans_le ht.1).trans_le (le_div_self ht'.le hs' hs.2),
      (div_lt_one hs').mpr hts⟩
  obtain ⟨hu,hv,hd⟩ := hsub hratio
  rw [preimage_closure U c hs',preimage_closure V c ht',← compose c hs' t,
    preimage_comp,preimage_comp,preimage_comp]
  exact ⟨preimage_mono hu,preimage_mono hv,hd.preimage _⟩

end MixedInset
end UniqueCFT.Entropy.Planar
end
