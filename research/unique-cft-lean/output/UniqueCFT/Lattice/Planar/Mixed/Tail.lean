module

public import UniqueCFT.Lattice.Planar.Mixed.Support
public import UniqueCFT.Lattice.Planar.Tail

/-! Reading the complement of a possibly unbounded open region.
First remove all its bounded pieces by local updates, and then use
the uniform remote-record estimate on the original lattice sequence. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar

open MeasureTheory Coupling Narrow Set Metric
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {μ : FieldLaw} {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {U V : Set ℂ} {g : TemperedField → ℂ}

theorem Patch.with_core (hu : IsOpen U) (hn : U.Nonempty) (hb : Bornology.IsBounded U)
    (hc : CurveCover (frontier U)) (hv : IsOpen V) (hs : closure U ⊆ V) :
    ∃ i : Patch, i.core = U ∧ closure i.window ⊆ V := by
  obtain ⟨i,hi,he⟩ := Patch.covers_compact hv (hn.mono (subset_closure.trans hs)) hs
    hb.isCompact_closure
  exact ⟨⟨U,i.window,hn,hu,i.open_window,i.bounded,he.trans i.inside,hc,i.window_cover⟩,rfl,hi⟩

namespace Records

variable (D : Records μ) (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hg : AEStronglyMeasurable[globalGerm] g μ.toMeasure)
    (hb : ∃ K : ℝ, ∀ᵐ x ∂μ.toMeasure, ‖g x‖ ≤ K)
    (hloc : ∀ j : Patch, closure j.window ⊆ V →
      AEStronglyMeasurable[localGerm j.coreᶜ] g μ.toMeasure)

include D hμ hg hb hloc

theorem ignore_bounded (ho : IsOpen U) (hU : Bornology.IsBounded U)
    (hc : CurveCover (frontier U)) (hi : U ⊆ V) :
    AEStronglyMeasurable[localGerm Uᶜ] g μ.toMeasure := by
  rcases U.eq_empty_or_nonempty with h|h
  · rw [h,compl_empty]
    exact hg
  obtain ⟨i,rfl,_⟩ := Patch.with_core ho h hU hc isOpen_univ (subset_univ (closure U))
  let S := {j : Patch | closure j.window ⊆ V}
  have hf : D.system.Fine (i.core \ ∅) S := by
    intro z hz
    obtain ⟨d,hd,he⟩ := isOpen_iff.mp i.open_core z hz.1
    exact ⟨d,hd,fun _ hj => hj.trans (he.trans hi)⟩
  have he := D.remove_of_cut (D.split (ν := ν) hμ) (locallyGenerated (ν := ν) hμ)
    isCompact_empty CurveCover.empty i S hf
  obtain ⟨K,hK⟩ := hb
  have hu : MemLp g 2 μ.toMeasure := MemLp.of_bound (hg.mono (localGerm_le _)) K hK
  let x : Space globalGerm μ.toMeasure :=
    ⟨hu.toLp g,mem_lpMeas_iff_aestronglyMeasurable.mpr (hg.congr hu.coeFn_toLp.symm)⟩
  exact (he x (fun j => (hloc j.val j.property.1).congr hu.coeFn_toLp.symm)).congr
    hu.coeFn_toLp

theorem ignore_open (ho : IsOpen V) (hc : CurveCover (frontier V)) :
    AEStronglyMeasurable[localGerm Vᶜ] g μ.toMeasure := by
  have h (j : ℕ) :
      AEStronglyMeasurable[localGerm (Vᶜ ∪ (ball 0 (j:ℝ))ᶜ)] g μ.toMeasure := by
    rw [← compl_inter]
    refine D.ignore_bounded hμ hg hb hloc (ho.inter isOpen_ball)
      (isBounded_ball.subset inter_subset_right) ?_ inter_subset_left
    exact (hc.union ((CurveCover.sphere 0 _).mono frontier_ball_subset_sphere)).mono
      ((frontier_inter_subset _ _).trans (union_subset_union inter_subset_left inter_subset_right))
  have hv : CurveCover (frontier Vᶜ) := by rw [frontier_compl]; exact hc
  obtain ⟨K,hK⟩ := hb
  have hr : MemLp (fun x => (g x).re) 2 μ.toMeasure :=
    MemLp.of_bound (hg.re.mono (localGerm_le _)) K (hK.mono fun _ hx => by
      rw [Real.norm_eq_abs]; exact (Complex.abs_re_le_norm _).trans hx)
  have hi : MemLp (fun x => (g x).im) 2 μ.toMeasure :=
    MemLp.of_bound (hg.im.mono (localGerm_le _)) K (hK.mono fun _ hx => by
      rw [Real.norm_eq_abs]; exact (Complex.abs_im_le_norm _).trans hx)
  have hr' := localGerm_away (ν := ν) hμ hv hr (fun j => (h j).re)
  have hi' := localGerm_away (ν := ν) hμ hv hi (fun j => (h j).im)
  apply ((Complex.continuous_ofReal.comp_aestronglyMeasurable hr').add
    ((Complex.continuous_ofReal.comp_aestronglyMeasurable hi').mul_const Complex.I)).congr
  exact Filter.Eventually.of_forall fun ω => Complex.re_add_im (g ω)

end Records
end UniqueCFT.Entropy.Planar
end
