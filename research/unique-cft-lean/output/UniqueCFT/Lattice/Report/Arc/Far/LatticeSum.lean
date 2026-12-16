module

public import UniqueCFT.Lattice.Report.Arc.Far.Beyond
public import UniqueCFT.Analysis.Rigidity.Profile.TailSum
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.Ring

/-! A margin strictly above dimension three gives an absolutely
summable unrestricted lattice series. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Far

open QFTModel.Ising3D Rigidity.Profile
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)
open scoped Classical

theorem Beyond.summable {V : Type*} [NormedAddCommGroup V] [CompleteSpace V]
    {F : Site → V} (hf : Beyond 3 F) : Summable F := by
  obtain ⟨s,hs,K,hK,hf⟩ := hf
  let G := fun z : Site => if ‖realPoint z‖ ≤ 1 then (0:V) else F z
  obtain ⟨_,_,hu⟩ := tail_sum V (sub_pos.mpr hs)
  have hg : Summable G := by
    refine (hu K 1 G hK le_rfl (fun _ hz => ite_eq_left hz) ?_).1
    intro z hz
    rw [show G z = F z from ite_eq_right hz.not_ge,show 3+(s-3) = s by ring,
      div_eq_mul_inv,←Real.rpow_neg (norm_nonneg _)]
    exact hf z hz.le
  have hh : Summable (fun z => F z-G z) := by
    refine summable_of_ne_finset_zero (s := box 1) fun z hz => ?_
    have he : ¬‖realPoint z‖ ≤ 1 := by
      rw [real_norm]
      exact fun h => hz (mem_box_iff_latticeRadius_le.mpr (by exact_mod_cast h))
    rw [show G z = F z from ite_eq_right he,sub_self]
  exact (hh.add hg).congr fun z => sub_add_cancel _ _

end UniqueCFT.Report.Arc.Far
end
