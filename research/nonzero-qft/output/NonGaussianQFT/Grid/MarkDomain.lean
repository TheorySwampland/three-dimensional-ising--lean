module

public import NonGaussianQFT.Grid.MarkBasic
public import NonGaussianQFT.Current.MarkCongr

/-! The marked-component masses on a lattice domain are independent of its
ambient graph. This follows from the partition identity on all subdomains. -/

@[expose] public section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid

open RandomCurrent

variable {D S W U : Finset Site}

private theorem sum_markBlock_inside (hw : W ⊆ S) (hs : S ⊆ D) :
    (∑ U ∈ S.powerset with W ⊆ U, (graph D).markBlock (inside D U) (inside D W) *
      Z (S \ U) ^ 2) = Z S ^ 2 := by
  have he := (graph D).sum_markBlock (inside D S) (inside D W) (inside_mono D hw)
  rw [sum_inside_powerset hw hs, Z_inside hs] at he
  refine Eq.trans ?_ he
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [← inside_sdiff, Z_inside (Finset.sdiff_subset.trans hs)]

/-- The vacuum disclosure mass supported on `U` agrees with that of the
intrinsic graph, even if its original ambient vertex set is larger. -/
theorem markBlock_inside (hw : W ⊆ U) (hu : U ⊆ D) :
    (graph D).markBlock (inside D U) (inside D W) = block U W := by
  have hm := markBlock_unique Z
    (fun T => (graph D).markBlock (inside D T) (inside D W))
    (fun T => (graph U).markBlock (inside U T) (inside U W))
    hw (Z_pos _) (fun _ ht hwT => sum_markBlock_inside hwT (ht.trans hu))
      (fun _ ht hwT => sum_markBlock_inside hwT ht)
  simpa only [inside_self, block] using hm

/-- The disclosure probability on any induced region is intrinsic. -/
theorem vacancy_inside (hw : W ⊆ U) (hu : U ⊆ S) (hs : S ⊆ D) :
    (graph D).vacancy (inside D S) (inside D W) (inside D U) = vacancy S W U := by
  rw [Graph.vacancy, markBlock_inside hw (hu.trans hs), ← inside_sdiff,
    Z_inside (Finset.sdiff_subset.trans hs), Z_inside hs, vacancy]

/-- Transport the surviving two-point function to the lattice domain,
including at sites outside the surviving set. -/
theorem survival_inside (hw : W ⊆ S) (hs : S ⊆ D) (x y : ↥D) :
    (graph D).survival (inside D S) (inside D W) x y = survival S W x.val y.val := by
  rw [Graph.survival, sum_inside_powerset hw hs, survival]
  refine Finset.sum_congr rfl fun U hU => ?_
  obtain ⟨hu, hwU⟩ := Finset.mem_filter.mp hU
  rw [vacancy_inside hwU (Finset.mem_powerset.mp hu) hs, ← inside_sdiff,
    corrIn_inside (Finset.sdiff_subset.trans hs)]

/-- All disclosures, with their vacuum exteriors, exhaust the partition sum. -/
theorem sum_block (hw : W ⊆ D) :
    (∑ U ∈ D.powerset with W ⊆ U, block U W * Z (D \ U) ^ 2) = Z D ^ 2 := by
  refine Eq.trans ?_ (sum_markBlock_inside hw (Finset.Subset.refl D))
  refine Finset.sum_congr rfl fun U hU => ?_
  obtain ⟨hu, hwU⟩ := Finset.mem_filter.mp hU
  rw [markBlock_inside hwU (Finset.mem_powerset.mp hu)]

/-- Normalization of the disclosed-set distribution. -/
theorem sum_vacancy (hw : W ⊆ D) :
    (∑ U ∈ D.powerset with W ⊆ U, vacancy D W U) = 1 := by
  simp only [vacancy, div_pow, ← mul_div_assoc, ← Finset.sum_div, sum_block hw]
  exact div_self (pow_ne_zero _ (Z_pos D).ne')

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid
