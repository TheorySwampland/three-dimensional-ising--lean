module

public import UniqueCFT.Geometry.Pulse.LayerComponent
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Tactic.Linarith

/-! A compact change above a flat level is a finite succession of
changes over single intervals. This is what permits the use of one
rectangular opening at a time, even for a disconnected support. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.Layer

open Set

structure Single (L β : ℝ) (f g : ℝ → ℝ) : Prop where
  mono : f ≤ g
  height : ∀ x, g x ≤ f x + β
  changes : ∃ x, g x ≠ f x
  flat : ∃ c b d : ℝ, closure {x | g x ≠ f x} ⊆ Ioo b d ∧
    Icc b d ⊆ Ioo 0 L ∩ {x | f x = c}

variable {L β c : ℝ} {f g u : ℝ → ℝ} {P : (ℝ → ℝ) → Prop}

private theorem single_of_mask (hm : f ≤ u) (hd : ∀ x, u x ≤ f x + β)
    {A : Set ℝ} (ho : IsOpen A) (hi : A ⊆ Ioo 0 L ∩ {x | f x = c})
    (ha : closure {x | u x ≠ f x} ⊆ A) (i : ℝ) (hne : ∃ x, u x ≠ mask A i f u x) :
    Single L β (mask A i f u) u := by
  obtain ⟨h₁,h₂⟩ := mask_le A i hm
  refine ⟨h₂,fun x => (hd x).trans (add_le_add_left (h₁ x) _),hne,?_⟩
  have hs := mask_inside ho ha i
  have hk := isCompact_Icc.of_isClosed_subset isClosed_closure
    (hs.trans ((connectedComponentIn_subset _ _).trans
      ((hi.trans inter_subset_left).trans Ioo_subset_Icc_self)))
  obtain ⟨x,hx⟩ := hne
  obtain ⟨b,d,hb,he⟩ := compact_inside_interval hk ⟨x,subset_closure hx⟩ ho hs
  refine ⟨c,b,d,hb,fun y hy => ?_⟩
  have hw := hi (connectedComponentIn_subset _ _ (he hy))
  exact ⟨hw.1,by simpa only [mem_ofPred_eq,mask,ite_eq_left (he hy)] using hw.2⟩

/-- No continuity hypothesis is needed for the property being transferred. -/
theorem Raise.induction_lip (h : Raise L β f g) (hf : Lip f) (hg : Lip g)
    (hp : P f) (step : ∀ {u v}, Lip u → Lip v → f ≤ u → v ≤ g →
      Single L β u v → P u → P v) : P g := by
  classical
  obtain ⟨c,hd⟩ := h.flat
  let A := Ioo 0 L ∩ interior {x | f x = c}
  have ho : IsOpen A := isOpen_Ioo.inter isOpen_interior
  have hi : A ⊆ Ioo 0 L ∩ {x | f x = c} := inter_subset_inter_right _ interior_subset
  have hk := isCompact_Icc.of_isClosed_subset isClosed_closure
    ((hd.trans inter_subset_left).trans Ioo_subset_Icc_self)
  obtain ⟨t,ht⟩ := hk.elim_finite_subcover (connectedComponentIn A)
    (fun _ => ho.connectedComponentIn)
    (fun x hx => mem_iUnion.mpr ⟨x,mem_connectedComponentIn (hd hx)⟩)
  have aux (s : Finset ℝ) {u : ℝ → ℝ} (hu : Lip u) (h₁ : f ≤ u) (h₂ : u ≤ g)
      (hs : closure {x | u x ≠ f x} ⊆ ⋃ i ∈ s, connectedComponentIn A i) : P u := by
    induction s using Finset.induction_on generalizing u with
    | empty =>
      have he : u = f := by
        ext x
        by_contra hn
        have hx := hs (subset_closure (show x ∈ {y | u y ≠ f y} from hn))
        simp at hx
      exact he ▸ hp
    | @insert i s _ ih =>
      rw [Finset.set_biUnion_insert] at hs
      have ha : closure {x | u x ≠ f x} ⊆ A := by
        intro x hx
        have hh : {x | u x ≠ f x} ⊆ {x | g x ≠ f x} := by
          intro y hy he
          exact hy (le_antisymm ((h₂ y).trans_eq he) (h₁ y))
        exact hd (closure_mono hh hx)
      obtain ⟨h₃,h₄⟩ := mask_le A i h₁
      have hv := hf.mask hu (subset_closure.trans ha) i
      have hw : P (mask A i f u) := by
        refine ih hv h₃ (h₄.trans h₂) ?_
        intro x hx
        obtain ⟨hv',hn⟩ := mask_outside ho i f u hx
        exact (hs hv').resolve_left hn
      by_cases he : ∃ x, u x ≠ mask A i f u x
      · exact step hv hu h₃ h₂
          (single_of_mask h₁ (fun x => (h₂ x).trans (h.height x)) ho hi ha i he) hw
      push Not at he
      exact (funext he).symm ▸ hw
  exact aux t hg h.mono le_rfl ht

theorem Profile.sandwich (hf : Profile L f) (hg : Profile L g) (hu : Lip u)
    (hf' : f ≤ u) (hg' : u ≤ g) : Profile L u := by
  obtain ⟨r,hr,h₁⟩ := hf.near
  obtain ⟨s,hs,h₂⟩ := hg.near
  refine ⟨hu,min r s,lt_min hr hs,fun x hx => ?_⟩
  have h₃ := h₁ x (hx.imp (fun he => he.trans (min_le_left _ _))
    (fun he => (sub_le_sub_left (min_le_left _ _) _).trans he))
  have h₄ := h₂ x (hx.imp (fun he => he.trans (min_le_right _ _))
    (fun he => (sub_le_sub_left (min_le_right _ _) _).trans he))
  exact le_antisymm ((hg' x).trans_eq h₄) (h₃.symm.trans_le (hf' x))

theorem Raise.induction (h : Raise L β f g) (hf : Profile L f) (hg : Profile L g)
    (hp : P f) (step : ∀ {u v}, Profile L u → Profile L v → f ≤ u → v ≤ g →
      Single L β u v → P u → P v) : P g := by
  refine h.induction_lip hf.lip hg.lip hp (fun hu hv h₁ h₂ hs => ?_)
  exact step (hf.sandwich hg hu h₁ (hs.mono.trans h₂))
    (hf.sandwich hg hv (h₁.trans hs.mono) h₂) h₁ h₂ hs

end UniqueCFT.Geometry.Pulse.Layer
end
