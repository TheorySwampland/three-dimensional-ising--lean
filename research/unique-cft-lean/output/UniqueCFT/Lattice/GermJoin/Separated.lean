module

public import UniqueCFT.Lattice.GermJoin.Tile
public import UniqueCFT.Entropy.Transfer.GermField
public import UniqueCFT.Entropy.Planar.Basis.Join

/-! Binary generation at positive separation suffices for any finite
family of inwardly displaced square tiles, under the original field
law and a fixed target record. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Coupling

open Set Metric Filter MeasureTheory Bornology Entropy.Kosaki Narrow.Germ
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

theorem localField_empty : localField ∅ = ⊥ := by
  apply le_bot_iff.mp
  refine iSup_le fun f => iSup_le fun _ => iSup_le fun ht => ?_
  have hf : f = 0 := by
    ext x
    by_contra hx
    exact ht (subset_tsupport _ (show f x ≠ 0 from hx))
  rw [hf]
  exact (show Measurable[⊥] (fun ξ : TemperedField => ξ 0) by
    simp only [map_zero]; exact measurable_const).comap_le

theorem localGerm_empty : localGerm ∅ = ⊥ := by
  apply le_bot_iff.mp
  refine (localGerm_le_planeGerm _).trans
    ((planeGerm_le_localField _ zero_lt_one).trans ?_)
  simp [localField_empty]

/-- The positive-gap interchange property on bounded plane records. -/
def SeparatedJoin (μ : FieldLaw) : Prop :=
  ∀ {U V : Set ℂ}, IsBounded U → IsBounded V → ∀ {d : ℝ}, 0 < d →
    (∀ x ∈ U, ∀ y ∈ V, d ≤ dist x y) →
    lpMeas ℝ ℝ (localGerm (U ∪ V)) 2 μ.toMeasure ≤
      lpMeas ℝ ℝ (localGerm U ⊔ localGerm V) 2 μ.toMeasure

abbrev FieldRecord := Set.Iic (inferInstance : MeasurableSpace TemperedField)

variable {μ : FieldLaw} {l η : ℝ}

theorem SeparatedJoin.patches_le (h : SeparatedJoin μ)
    (m : FieldRecord)
    (hl : 0 < l) (hη : 0 < η) (s : Finset PlaneSite)
    (ht : ∀ i ∈ s, localGerm (tile l η i) ≤ m.val) :
    lpMeas ℝ ℝ (localGerm (patches s l η)) 2 μ.toMeasure ≤ lpMeas ℝ ℝ m.val 2 μ.toMeasure := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [show patches ∅ l η = ∅ by simp [patches], localGerm_empty]
    exact lpMeas_mono _ bot_le
  | @insert i s hi ih =>
    have he : patches (insert i s) l η = tile l η i ∪ patches s l η := by
      rw [patches, Finset.set_biUnion_insert]
      rfl
    rw [he]
    refine (h (tile_compact _ _ _).isBounded (patches_compact _ _ _).isBounded
      (mul_pos zero_lt_two hη) ?_).trans (Entropy.Planar.lpMeas_sup_le
        (localGerm_le _) (localGerm_le _) m.property (lpMeas_mono _ (ht _ (Finset.mem_insert_self _ _)))
        (ih (fun j hj => ht _ (Finset.mem_insert_of_mem hj))))
    intro x hx y hy
    obtain ⟨j, hj, hu⟩ := mem_iUnion₂.mp hy
    exact tile_separation (i := i) (j := j) hl (fun e => hi (e.symm ▸ hj)) hx hu

end UniqueCFT.Coupling
end
