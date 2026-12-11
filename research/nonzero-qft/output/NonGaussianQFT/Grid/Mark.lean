module

public import NonGaussianQFT.Grid.MarkDomain
public import NonGaussianQFT.Grid.Translate

/-! The marked vacuum law and surviving pair function are translation invariant.
The block identity transports along with the two vacuum partition sums. -/

@[expose] public section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid

open RandomCurrent

theorem translate_sdiff (z : Site) (D U : Finset Site) :
    translate z (D \ U) = translate z D \ translate z U := by
  ext x
  simp only [mem_translate, Finset.mem_sdiff]

theorem translate_inter (z : Site) (D U : Finset Site) :
    translate z (D ∩ U) = translate z D ∩ translate z U := by
  ext x
  simp only [mem_translate, Finset.mem_inter]

theorem translate_subset_translate {z : Site} {U S : Finset Site} :
    translate z U ⊆ translate z S ↔ U ⊆ S := by
  refine ⟨?_, translate_mono z⟩
  intro h x hx
  exact add_mem_translate.mp (h (add_mem_translate.mpr hx))

/-- Translation gives a bijection between the two families of possible
disclosed sets, including the empty family for marks outside the domain. -/
theorem sum_translate_powerset (z : Site) (S W : Finset Site) (F : Finset Site → ℝ) :
    (∑ T ∈ (translate z S).powerset with translate z W ⊆ T, F T) =
      ∑ U ∈ S.powerset with W ⊆ U, F (translate z U) := by
  symm
  refine Finset.sum_bij (fun U _ => translate z U) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro U hU
    simpa only [Finset.mem_filter, Finset.mem_powerset, translate_subset_translate] using hU
  · intro U _ V _ he
    exact Finset.Subset.antisymm (translate_subset_translate.mp he.subset)
      (translate_subset_translate.mp he.symm.subset)
  · intro T hT
    have he : translate z (translate (-z) T) = T := by
      rw [translate_translate, neg_add_cancel, translate_zero]
    refine ⟨translate (-z) T, ?_, he⟩
    rw [Finset.mem_filter, Finset.mem_powerset, ← translate_subset_translate (z := z),
      ← translate_subset_translate (z := z) (U := W), he]
    simpa only [Finset.mem_filter, Finset.mem_powerset] using hT

private theorem block_translate_of_subset (z : Site) {U W : Finset Site} (hw : W ⊆ U) :
    block (translate z U) (translate z W) = block U W := by
  refine markBlock_unique Z (fun T => block (translate z T) (translate z W))
    (fun T => block T W) hw (Z_pos _) ?_ (fun _ _ h => sum_block h)
  intro T _ hwT
  have he := sum_block (translate_mono z hwT)
  rw [sum_translate_powerset, Z_translate] at he
  simpa only [← translate_sdiff, Z_translate] using he

private theorem block_inter (U W : Finset Site) : block U (W ∩ U) = block U W := by
  have he : inside U (W ∩ U) = inside U W := by
    ext x
    simp
  rw [block, he, block]

theorem block_translate (z : Site) (U W : Finset Site) :
    block (translate z U) (translate z W) = block U W := by
  rw [← block_inter (translate z U), ← translate_inter,
    block_translate_of_subset z Finset.inter_subset_right, block_inter]

theorem vacancy_translate (z : Site) (D W U : Finset Site) :
    vacancy (translate z D) (translate z W) (translate z U) = vacancy D W U := by
  rw [vacancy, block_translate, ← translate_sdiff, Z_translate, Z_translate, vacancy]

/-- Simultaneous translation of the domain, marks and endpoints preserves
the surviving two-point function. -/
theorem survival_translate (z : Site) (D W : Finset Site) (x y : Site) :
    survival (translate z D) (translate z W) (x + z) (y + z) = survival D W x y := by
  rw [survival, sum_translate_powerset, survival]
  exact Finset.sum_congr rfl fun U _ => by
    rw [vacancy_translate, ← translate_sdiff, G_translate]

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid
