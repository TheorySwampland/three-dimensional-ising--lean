module

public import UniqueCFT.Lattice.Planar.SplitIntermediate
public import UniqueCFT.Lattice.Reserve.Neighborhood
public import UniqueCFT.Entropy.Planar.Split.Anchor
public import UniqueCFT.Entropy.Planar.Split.Weight

/-! Local type I splitting on the actual magnetic plane. Two-sided
comparison of the ring with the far exterior gives a bounded change
of weight inside the large stage. The resulting projection resets
the ring independently of the exterior. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar

open MeasureTheory Set Coupling PulseWord.Algebra
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {μ : FieldLaw} {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {U V : Set ℂ}

namespace SplitGeometry

variable (I : SplitGeometry U V)

theorem rings_in_window :
    localGerm I.i.ring ⊔ localGerm I.k.ring ≤ localGerm I.k.window :=
  sup_le (localGerm_mono (I.i.ring_inside.trans (I.inside_k.trans I.k.inside)))
    (localGerm_mono I.k.ring_inside)

theorem rings_shared :
    localGerm I.i.ring ⊔ localGerm I.k.ring ≤ localGerm (I.i.core ∪ I.j.core)ᶜ :=
  sup_le (localGerm_mono I.ring_shared) (localGerm_mono (I.k.ring_outside.trans I.far_shared))

variable (D : Records μ) (hμ : IsSubsequentialScalingLimit ν p a μ)
include hμ

theorem comparison : ∃ C : ℝ, 1 ≤ C ∧ ∀ s t,
    MeasurableSet[localGerm I.i.ring] s → MeasurableSet[localGerm I.k.coreᶜ] t →
      μ.toMeasure.real s * μ.toMeasure.real t ≤ C * μ.toMeasure.real (s ∩ t) ∧
      μ.toMeasure.real (s ∩ t) ≤ C * (μ.toMeasure.real s * μ.toMeasure.real t) := by
  obtain ⟨C,hC,h⟩ := exists_separated_germs (ν := ν) hμ
    (I.i.bounded.subset I.i.ring_inside) I.separated
  exact ⟨C,hC,fun s t hs ht => h s t (localGerm_le_planeGerm _ s hs)
    (localGerm_le_planeGerm _ t ht)⟩

include I in
theorem split : Nonempty (TypeI.Split (D.net U) (D.net V)) := by
  let c := D.correction I.k
  let A := D.correction I.i
  let B := D.correction I.j
  have hi : A.op ∈ c.stage (localGerm I.k.window) := I.i_le D hμ A.mem_stage
  have hj : B.op ∈ c.stage (localGerm I.k.window) := I.j_le D hμ B.mem_stage
  have hc : Commute A.op B.op :=
    VonNeumannAlgebra.mem_commutant_iff.mp ((I.apart D hμ).symm B.mem_stage) _ A.mem_stage
  have hf := localGerm_mono I.k.ring_outside
  have hz := localGerm_mono I.far_i
  have hz' := localGerm_mono I.far_j
  have he := localGerm_mono (I.i.ring_inside.trans (I.inside_k.trans I.k.inside))
  have hm := localGerm_le_globalGerm I.k.window
  obtain ⟨w,hw,hl,h⟩ := exists_split_weight (localGerm_le I.i.ring) hf
    (localGerm_le I.k.coreᶜ) ((seed_record A B c).mono (localGerm_le _))
    (seed_lower A B c) (I.comparison (ν := ν) hμ)
    (fun _ hx => seed_adapted A B c hz hz' hf hm (D.reference I.k) hi hj (hx.mono he))
  have hw' := hw.measurable.mono I.rings_shared
  obtain ⟨t,d,hd,h₁,h₂,h₃⟩ := product_corner A B c hz hz' hc hi hj
    (hw.mono (I.rings_in_window.trans hm))
    (hw'.mono (localGerm_mono (compl_subset_compl.mpr subset_union_left)))
    (hw'.mono (localGerm_mono (compl_subset_compl.mpr subset_union_right)))
    (hw.measurable.mono I.rings_in_window) hl h
  exact I.split_of_corner D hμ d hd h₁ h₂ h₃

end SplitGeometry

/-- Every compact containment of open regions on the physical plane
admits an intermediate type I factor. The outer region need not be
bounded and neither boundary needs regularity. -/
theorem Records.localSplit (D : Records μ) (hμ : IsSubsequentialScalingLimit ν p a μ) :
    TypeI.LocalSplit D.net := by
  intro U V ho h
  rcases U.eq_empty_or_nonempty with rfl | hU
  · exact D.split_empty V
  obtain ⟨I⟩ := SplitGeometry.nonempty hU h ho
  exact I.split D hμ

end UniqueCFT.Entropy.Planar
end
