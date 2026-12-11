module

public import NonGaussianQFT.Grid.Domain
public import NonGaussianQFT.Current.Avoid

/-! Marked vacuum components and surviving two-point functions on lattice
domains. Subsets of the finite vertex type can be summed as lattice sets. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid

/-- The mass of current pairs on `U` for which every component meets a mark. -/
def block (U W : Finset Site) : ℝ := (graph U).markBlock Finset.univ (inside U W)

/-- The probability of disclosing exactly `U` from the marks in `W` when
`W ⊆ U ⊆ D`. -/
def vacancy (D W U : Finset Site) : ℝ := block U W * (Z (D \ U) / Z D) ^ 2

/-- The two-point function averaged over the domain that survives disclosure. -/
def survival (D W : Finset Site) (x y : Site) : ℝ :=
  ∑ U ∈ D.powerset with W ⊆ U, vacancy D W U * G (D \ U) x y

theorem block_nonneg (U W : Finset Site) : 0 ≤ block U W :=
  (graph U).markBlock_nonneg _ _

theorem vacancy_nonneg (D W U : Finset Site) : 0 ≤ vacancy D W U :=
  mul_nonneg (block_nonneg _ _) (sq_nonneg _)

theorem survival_nonneg (D W : Finset Site) (x y : Site) : 0 ≤ survival D W x y :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (vacancy_nonneg _ _ _) (G_nonneg _ _ _)

variable {D S W U : Finset Site}

theorem inside_mono (D : Finset Site) (h : U ⊆ S) : inside D U ⊆ inside D S :=
  fun _ hx => mem_inside.mpr (h (mem_inside.mp hx))

theorem inside_subset_iff (h : U ⊆ D) : inside D U ⊆ inside D S ↔ U ⊆ S := by
  refine ⟨?_, inside_mono D⟩
  intro hs x hx
  exact mem_inside.mp (hs (show (⟨x, h hx⟩ : ↥D) ∈ inside D U from mem_inside.mpr hx))

theorem inside_sdiff (D S U : Finset Site) : inside D (S \ U) = inside D S \ inside D U := by
  ext x
  simp

/-- Reindex all subsets of a lattice region containing the marks as subsets
of its image in an ambient graph. -/
theorem sum_inside_powerset (hw : W ⊆ S) (hs : S ⊆ D) (F : Finset ↥D → ℝ) :
    (∑ T ∈ (inside D S).powerset with inside D W ⊆ T, F T) =
      ∑ U ∈ S.powerset with W ⊆ U, F (inside D U) := by
  symm
  refine Finset.sum_bij (fun U _ => inside D U) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro U hU
    obtain ⟨hu, hwU⟩ := Finset.mem_filter.mp hU
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (inside_mono D (Finset.mem_powerset.mp hu)), inside_mono D hwU⟩
  · intro U hU V hV he
    have hu := (Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1).trans hs
    have hv := (Finset.mem_powerset.mp (Finset.mem_filter.mp hV).1).trans hs
    exact Finset.Subset.antisymm ((inside_subset_iff hu).mp he.subset)
      ((inside_subset_iff hv).mp he.symm.subset)
  · intro T hT
    obtain ⟨ht, htW⟩ := Finset.mem_filter.mp hT
    let U := T.image Subtype.val
    have he : inside D U = T := by
      ext x
      simp [U]
    have hu : U ⊆ S := by
      intro x hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      exact mem_inside.mp (Finset.mem_powerset.mp ht ha)
    have hwU : W ⊆ U := (inside_subset_iff (hw.trans hs)).mp (by rw [he]; exact htW)
    exact ⟨U, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hu, hwU⟩, he⟩

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid
end
