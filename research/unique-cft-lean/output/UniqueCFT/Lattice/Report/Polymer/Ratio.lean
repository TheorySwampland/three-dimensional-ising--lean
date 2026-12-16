module

public import UniqueCFT.Lattice.Report.Polymer.Mass
public import UniqueCFT.Lattice.Report.Polymer.Cavity
import Mathlib.Tactic.Ring

/-! With a complete common layer of hidden pins, changing the outer
observation region multiplies the hidden density by an exterior
factor. This holds before any interior variables are summed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Hidden

open Polymer QFTModel.Ising3D
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {D : ℕ} {V : Allowed P D} {O T J K : Finset Site}

theorem independent_ratio (H : Hidden V) (ho : Wall O T) (h : O ∪ T ⊆ J)
    (hk : O ∪ T ⊆ K) :
    Density.Independent O (fun a x => H.density J a x / H.density K a x) := by
  intro a x y he
  have ext (U : Finset Site) (hu : ∀ i ∈ U, i ∉ O) :
      H.evidence U a (H.pins ∅ x) = H.evidence U a (H.pins ∅ y) :=
    H.evidence_congr fun i hi => ⟨rfl,by simp [pins,he i (hu i hi)]⟩
  have eq (U : Finset Site) := ext (U \ (O ∪ T))
    (fun _ hi hu => (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_left _ hu))
  have hp : H.Pinned T (H.pins ∅ x) := fun i _ => ⟨x i,by simp [pins]⟩
  obtain ⟨w,hw⟩ := H.wall_pin hp
  obtain ⟨c,hx⟩ := hw a
  have hy := (ext T (fun _ hi => Finset.disjoint_right.mp ho.apart hi)).symm.trans hx
  simp only [density,← Complex.ofReal_div,Complex.ofReal_inj]
  rw [div_eq_div_iff (H.mass_pos _ _ _).ne' (H.mass_pos _ _ _).ne',
    H.separate_mass ho h a _ hx,H.separate_mass ho hk a _ hy,
    H.separate_mass ho h a _ hy,H.separate_mass ho hk a _ hx,eq J,eq K]
  ring

end UniqueCFT.Report.Hidden
end
