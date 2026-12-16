module

public import UniqueCFT.Lattice.Report.Null.Dense

/-! It suffices to check an identity between continuous operators
on finite cylinder readings with absolute value at most one. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open QFTModel.Ising3D Filter
open scoped Classical Topology

variable {Y Z : Type}

local instance (priority := high) denseTopology (Y : Type) : TopologicalSpace ↥(localized Y) := localTopology Y

theorem localized_ext (a : Y)
    {F G : ↥(localized Y) →ₗ[ℝ] ↥(localized Z)} (hF : Continuous F) (hG : Continuous G)
    (h : ∀ m (f : ↥(localized Y)), Reads (box m) f.val → (∀ y, |f.val y| ≤ 1) → F f = G f) :
    F = G := by
  have he (m : ℕ) (f : ↥(localized Y)) (hf : Reads (box m) f.val) : F f = G f := by
    let r : ℝ := gauge 0 f + 1
    have hr : 0 < r := add_pos_of_nonneg_of_pos (apply_nonneg _ _) zero_lt_one
    have hp : Reads (box m) (r⁻¹ • f).val := by
      intro x y hxy
      simp only [Submodule.coe_smul,Pi.smul_apply,hf x y hxy]
    have hb (y : Site → Y) : |(r⁻¹ • f).val y| ≤ 1 := by
      rw [Submodule.coe_smul,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hr),
        inv_mul_le_iff₀ hr,mul_one]
      exact (gauge_point 0 f y).trans (le_add_of_nonneg_right zero_le_one)
    have hh := congrArg (r • ·) (h m _ hp hb)
    simpa only [map_smul,smul_inv_smul₀ hr.ne'] using hh
  have := (local_withSeminorms Z).isTopologicalAddGroup
  have hc : Continuous (fun f => gauge 0 (F f - G f)) :=
    ((local_withSeminorms Z).continuous_seminorm 0).comp (hF.sub hG)
  apply LinearMap.ext
  intro f
  have ht := (hc.tendsto f).comp (boxCut_limit a f)
  have hz : gauge 0 (F f - G f) = 0 := by
    refine tendsto_nhds_unique ht ((tendsto_const_nhds (x := (0:ℝ))).congr fun j => ?_)
    simp only [Function.comp_apply,he j _ (boxCut_reads a j f),sub_self,map_zero]
  refine Subtype.ext (funext fun x => ?_)
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm ((gauge_point 0 (F f-G f) x).trans_eq hz)
    (abs_nonneg _)))

end UniqueCFT.Report.Null
end
