module

public import UniqueCFT.Lattice.Report.Polymer.Mass

/-! Exact implementation of the local reference hypotheses by an
arbitrary allowed physical channel and its hidden auxiliary records. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Hidden

open Polymer QFTModel.Ising3D 
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (latticeRadius latticeRadius_eq_zero mem_box_iff_latticeRadius_le)
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {D : ℕ} {V : Allowed P D} (H : Hidden V) {I J S T : Finset Site}
    {i : Site} {a b : Site → P.menu.A} {x y : HiddenState H.State}

private theorem cavity_data (hi : i ∈ I) (hh : around i 3 ⊆ J) :
    cavity I i ⊆ J ∧ i ∈ cavity I i ∧ around i 2 ⊆ J ∧
    around i 2 ∪ (around i 3 \ around i 2) ⊆ J := by
  have hg : around i 2 ⊆ around i 3 := fun _ hj =>
    mem_around.mpr ((mem_around.mp hj).trans (by decide))
  exact ⟨Finset.inter_subset_right.trans (hg.trans hh),cavity_mem hi,hg.trans hh,
    Finset.union_subset (hg.trans hh) (Finset.sdiff_subset.trans hh)⟩

theorem field_congr (hi : i ∈ I) (hh : around i 3 ⊆ J)
    (hb : ∀ j ∈ around i 3, a j = b j) (he : ∀ j ∈ around i 3, x j = y j) :
    (H.density J).field (cavity I i) i a x = (H.density J).field (cavity I i) i b y := by
  obtain ⟨hI,hm,_,hU⟩ := cavity_data hi hh
  have hw : H.Pinned (around i 3 \ around i 2) (H.pins (cavity I i) x) :=
    fun _ hj => ⟨_,H.pins_fixed (fun h => (Finset.mem_sdiff.mp hj).2
      (Finset.mem_inter.mp h).2) x⟩
  have hu (j) (hj : j ∈ around i 3) :
      H.pins (cavity I i) x j = H.pins (cavity I i) y j := by simp [pins,he j hj]
  have h := H.reference_eq (b := a) (c := b) (around_wall i 2) hU hU (hI hm) (hI hm)
    (Finset.mem_inter.mp hm).2 (H.pins_free hm x) (H.pins_free hm y)
    hw (fun j hj => hu j (Finset.sdiff_subset hj))
    (fun j hj => ⟨hb j (mem_around.mpr ((mem_around.mp hj).trans (by decide))),
      hu j (mem_around.mpr ((mem_around.mp hj).trans (by decide)))⟩)
  funext z
  rw [H.density_field hI hm,H.density_field hI hm,h]

theorem density_reference (h : ∀ i ∈ S, around i 3 ⊆ J) :
    Density.Reference (H.density J) S := by
  have hs : S ⊆ J := fun i hi => h i hi (mem_around.mpr
    (by rw [sub_self,latticeRadius_eq_zero.mpr rfl];decide))
  refine ⟨fun _ hI => H.density_live (hI.trans hs),?_,?_,?_,?_⟩
  · intro I hI i hi a x
    obtain ⟨hu,hm,_,_⟩ := cavity_data hi (h i (hI hi))
    let K := H.kernel a (H.pins (cavity I i) x) (hu hm) (H.pins_free hm x)
    have he (z) : ‖(H.density J).field (cavity I i) i a x z‖ = K.mass z := by
      rw [H.density_field hu hm,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (K.positive z)]
    simp only [he,K.total,le_refl]
  · exact fun _ hI i hi _ _ hb => funext fun _ =>
      H.field_congr hi (h i (hI hi)) hb (fun _ _ => rfl)
  · exact fun _ hI i hi _ _ _ he => H.field_congr hi (h i (hI hi)) (fun _ _ => rfl) he
  · intro I hI i hi a x y he
    obtain ⟨hu,hm,h₂,_⟩ := cavity_data hi (h i (hI hi))
    have hc : H.Common (around i 2) a a (H.pins (cavity I i) x) (H.pins (cavity I i) y) := by
      intro j hj
      refine ⟨rfl,?_⟩
      by_cases h' : j ∈ I
      · simp [pins,cavity,hj,h']
      simp [pins,he j hj h']
    have hb := H.marginal_bound (hu hm) (hu hm) (H.pins_free hm x) (H.pins_free hm y) h₂ h₂ hc
    simp only [H.density_field hu hm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact hb

theorem density_regular {ι : Type} (o : P.menu.A) (x : HiddenState H.State)
    (h : ∀ i ∈ S, around i 3 ⊆ J)
    {G : ι → Gate P.menu.A H.State} {U : Finset ι} (hl : Gate.Light G U) (hv : Gate.Valid G U) :
    Density.Regular (H.density J * Gate.active G U) S radius budget :=
  Gate.regular o x (H.density_supported J) (H.density_reference h) hl hv

end UniqueCFT.Report.Hidden
end
