module

public import UniqueCFT.Lattice.Report.Polymer.Solve
public import UniqueCFT.Lattice.Report.HiddenReference

/-! The finite complex density of an allowed hidden law with prescribed
outer pins. Summing any subset restores exactly the corresponding
partially pinned microscopic weight. -/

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

def pins (I : Finset Site) (x : HiddenState H.State) : H.Mask :=
  fun i => if i ∈ I then none else some (x i)

theorem pins_free (hi : i ∈ I) (x : HiddenState H.State) : H.pins I x i = none := ite_eq_left hi

theorem pins_fixed (hi : i ∉ I) (x : HiddenState H.State) : H.pins I x i = some (x i) :=
  ite_eq_right hi

theorem pins_erase (_hi : i ∈ I) (x : HiddenState H.State) (u : H.State i) :
    H.pins (I.erase i) (Function.update x i u) = H.fix (H.pins I x) i u := by
  funext j
  by_cases h : j = i
  · subst j
    simp [pins,fix]
  simp [pins,fix,h]

def density (J : Finset Site) : Density P.menu.A H.State :=
  fun a x => (H.mass J a (H.pins ∅ x) : ℂ)

theorem density_supported (J : Finset Site) : Density.Supported J (H.density J) := by
  intro a b x y ha hx
  have he : H.evidence J a (H.pins ∅ x) = H.evidence J b (H.pins ∅ y) :=
    H.evidence_congr fun j hj => ⟨ha _ hj,by simp [pins,hx _ hj]⟩
  rw [density,density,mass,mass,he]

theorem density_mass (hI : I ⊆ J) (a : Site → P.menu.A) (x : HiddenState H.State) :
    (H.density J).mass I a x = (H.mass J a (H.pins I x) : ℂ) := by
  induction I using Finset.strongInductionOn generalizing x with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with he|⟨i,hi⟩
    · subst I
      rw [Density.mass,total_empty]
      rfl
    have hh (t) : total (I.erase i) (H.density J a) (Function.update x i t) =
        (H.mass J a (H.fix (H.pins I x) i t) : ℂ) := by
      rw [← H.pins_erase hi]
      exact ih _ (Finset.erase_ssubset hi) ((Finset.erase_subset _ _).trans hI) _
    rw [Density.mass,total_erase hi]
    simp_rw [hh]
    rw [← Complex.ofReal_sum]
    refine congrArg Complex.ofReal ?_
    let K := H.kernel a (H.pins I x) (hI hi) (H.pins_free hi x)
    have hp := H.mass_pos J a (H.pins I x)
    rw [← div_eq_one_iff_eq hp.ne',Finset.sum_div]
    simpa only [K,kernel_mass] using K.total

theorem density_live (hI : I ⊆ J) : Density.Live (H.density J) I := by
  intro a x
  rw [H.density_mass hI]
  exact Complex.ofReal_ne_zero.mpr (H.mass_pos _ _ _).ne'

theorem density_field (hI : I ⊆ J) (hi : i ∈ I)
    (a : Site → P.menu.A) (x : HiddenState H.State) (z : H.State i) :
    (H.density J).field I i a x z =
      ((H.kernel a (H.pins I x) (hI hi) (H.pins_free hi x)).mass z : ℂ) := by
  rw [Density.field,H.density_mass ((Finset.erase_subset i I).trans hI),H.density_mass hI,
    H.pins_erase hi,H.kernel_mass,Complex.ofReal_div]

end UniqueCFT.Report.Hidden
end
