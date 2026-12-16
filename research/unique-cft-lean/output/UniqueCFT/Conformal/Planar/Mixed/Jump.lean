module

public import UniqueCFT.Lattice.Planar.Mixed.Buffer
public import UniqueCFT.Conformal.Modular.Table.Jump

/-! An increasing mixed family, with a buffer at any two distinct
parameters, has duality except at countably many cuts. Both the
quantum and the classical region are allowed to move. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.Records

open Coupling Set Modular.Table
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {μ : FieldLaw} {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    (D : Records μ) (hμ : IsSubsequentialScalingLimit ν p a μ)
    {U W V : ℝ → Set ℂ} {l r : ℝ}

include hμ

theorem countable_mixed_exception (hlr : l < r)
    (h : ∀ t ∈ Icc l r, PlanePartition (U t) (W t) (V t))
    (hm : ∀ s ∈ Icc l r, ∀ t ∈ Icc l r, s < t →
      (Bornology.IsBounded (U s) ∨ Bornology.IsBounded (V t)) ∧
      U s ⊆ U t ∧ V t ⊆ V s ∧ Disjoint (closure (U s)) (closure (V t))) :
    {s ∈ Ioo l r | (D.mixed (V s) (W s)).commutant ≠ D.mixed (U s) (W s)}.Countable := by
  let := space_separable globalGerm μ.toMeasure
  let c := fun t : ℝ => max l (min t r)
  have hc (t : ℝ) : c t ∈ Icc l r := ⟨le_max_left _ _,max_le hlr.le (min_le_right _ _)⟩
  have hmono : Monotone c := fun _ _ h => max_le_max le_rfl (min_le_min h le_rfl)
  have hie {s : ℝ} (hs : s ∈ Ioo l r) : c s = s :=
    (congrArg (max l) (min_eq_left hs.2.le)).trans (max_eq_right hs.1.le)
  have hm' : Monotone (fun t => D.mixed (U (c t)) (W (c t))) := by
    intro s t hst
    rcases (hmono hst).eq_or_lt with he | he
    · exact le_of_eq (congrArg (fun t => D.mixed (U t) (W t)) he)
    obtain ⟨_,hu,hv,_⟩ := hm _ (hc s) _ (hc t) he
    exact D.mixed_mono_partition hμ (h _ (hc s)) (h _ (hc t)) hu hv
  apply (countable_jump hm').mono
  rintro s ⟨hs,hne⟩ hr
  have hi := Ioo_subset_Icc_self hs
  apply hne
  refine le_antisymm ?_ (D.mixed_local (ν := ν) hμ (h s hi))
  have hh := hr.2
  simp only [hie hs] at hh
  apply hh
  rintro _ ⟨t,ht,rfl⟩
  have he : s < c t := lt_of_lt_of_le (lt_min ht hs.2) (le_max_right _ _)
  obtain ⟨hb,hu,hv,hd⟩ := hm _ hi _ (hc t) he
  exact D.mixed_buffer hμ (h _ hi) (h _ (hc t)) hb hu hv hd

end UniqueCFT.Entropy.Planar.Records
end
